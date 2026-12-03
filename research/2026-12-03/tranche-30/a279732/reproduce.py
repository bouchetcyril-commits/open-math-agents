"""Compile the portable A279732 bundle in a pinned Lake/Mathlib environment.

No download, source rewrite, or modification of the supplied Lake project.
Only Python's standard library is needed. Compilation is sequential.
"""
from pathlib import Path
import argparse
import ctypes
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time

BUNDLE = Path(__file__).resolve().parent
MODULES = [
    'OMAStatements/S_oeis_a279732',
    'OMAReductions/R_oeis_a279732_R1',
    'A279732CertificateBase', 'A279732Certificate12',
    'A279732ExactZero', 'A279732DecimalZero',
]


def memory(pid, handle):
    """Return resident bytes and available system bytes on Windows/Linux."""
    if os.name == 'nt':
        class PM(ctypes.Structure):
            _fields_ = [('cb', ctypes.c_ulong), ('faults', ctypes.c_ulong)] + [
                (s, ctypes.c_size_t) for s in ['peak', 'rss', 'a', 'b', 'c', 'd', 'e', 'f']]
        class SM(ctypes.Structure):
            _fields_ = [('length', ctypes.c_ulong), ('load', ctypes.c_ulong)] + [
                (s, ctypes.c_ulonglong) for s in ['total', 'available', 'a', 'b', 'c', 'd', 'e']]
        pm, sm = PM(), SM()
        pm.cb, sm.length = ctypes.sizeof(pm), ctypes.sizeof(sm)
        a = ctypes.windll.psapi.GetProcessMemoryInfo(
            ctypes.c_void_p(handle), ctypes.byref(pm), ctypes.sizeof(pm))
        b = ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(sm))
        if not a or not b:
            raise RuntimeError('Memory monitor failed')
        return pm.rss, sm.available
    if sys.platform.startswith('linux'):
        def fields(path):
            return {line.split(':', 1)[0]: int(line.split()[1]) * 1024
                    for line in Path(path).read_text().splitlines() if ':' in line
                    and len(line.split()) >= 2 and line.split()[1].isdigit()}
        return fields(f'/proc/{pid}/status')['VmRSS'], fields('/proc/meminfo')['MemAvailable']
    return None, None


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project', type=Path, required=True, help='Existing pinned Lake project')
    ap.add_argument('--lake', default='lake', help='Lake executable, default: lake on PATH')
    ap.add_argument('--build-dir', type=Path, default=BUNDLE / 'portable-build')
    ap.add_argument('--dependencies-only', action='store_true')
    ap.add_argument('--timeout', type=float, default=300, help='Seconds per Lean process')
    ap.add_argument('--in-lake', action='store_true', help=argparse.SUPPRESS)
    args = ap.parse_args()
    project, build = args.project.resolve(), args.build_dir.resolve()
    manifest = json.loads((BUNDLE / 'portable-sources.json').read_text(encoding='utf-8'))
    for relative, expected in manifest['sources'].items():
        if hashlib.sha256((BUNDLE / relative).read_bytes()).hexdigest() != expected['sha256']:
            raise RuntimeError(f'Source hash mismatch: {relative}')
    if (project / 'lean-toolchain').read_text().strip() != manifest['lean_toolchain']:
        raise RuntimeError('The Lake project has a different Lean toolchain')
    lake_manifest = json.loads((project / 'lake-manifest.json').read_text())
    mathlib = next((p for p in lake_manifest['packages'] if p['name'] == 'mathlib'), None)
    if mathlib is None or mathlib.get('rev') != manifest['mathlib_commit']:
        raise RuntimeError('The Lake manifest does not pin the expected Mathlib commit')
    if not args.in_lake:
        # Lake puts its own project cache before an inherited LEAN_PATH. Re-enter
        # Python inside `lake env`, then prepend our independent output directory.
        # Thus existing project copies of the OMA modules cannot shadow ours.
        lake_exe = shutil.which(args.lake)
        if lake_exe is None:
            raise RuntimeError(f'Lake executable not found: {args.lake}')
        # Absolute path survives cwd=project; preserve an elan proxy's basename.
        cmd = [os.path.abspath(lake_exe), 'env', sys.executable, str(Path(__file__).resolve()),
               '--project', str(project), '--build-dir', str(build),
               '--timeout', str(args.timeout), '--in-lake']
        if args.dependencies_only:
            cmd.append('--dependencies-only')
        return subprocess.call(cmd, cwd=project)
    lean = shutil.which('lean')
    if lean is None:
        raise RuntimeError('Lake did not provide lean on PATH')
    build.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(build) + os.pathsep + env.get('LEAN_PATH', '')
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    if ('version ' + manifest['lean_version']) not in version:
        raise RuntimeError(f'Unexpected compiler: {version}')
    records = []

    def run(name, source, output=None):
        log = build / (name.replace('/', '_') + '.log')
        source_root = BUNDLE / 'lib' if source.is_relative_to(BUNDLE / 'lib') else source.parent
        command = [lean, '--root=' + str(source_root)]
        if output is not None:
            output.parent.mkdir(parents=True, exist_ok=True)
            command += ['-o', str(output)]
        command.append(str(source))
        start, peak, minimum, stop = time.monotonic(), 0, None, None
        with log.open('wb') as stream:
            proc = subprocess.Popen(command, cwd=project, env=env, stdout=stream, stderr=subprocess.STDOUT)
            while proc.poll() is None:
                try:
                    rss, available = memory(proc.pid, int(proc._handle) if os.name == 'nt' else None)
                    if rss is not None:
                        peak = max(peak, rss)
                        minimum = available if minimum is None else min(minimum, available)
                        if rss > 5 * 1024**3: stop = 'process above 5 GiB'
                        if available < 8 * 1024**3: stop = 'system reserve below 8 GiB'
                except (OSError, KeyError, RuntimeError):
                    if proc.poll() is None: stop = 'memory monitor unavailable'
                if time.monotonic() - start > args.timeout: stop = 'timeout'
                if stop:
                    proc.terminate()
                    break
                time.sleep(0.5)
            code = proc.wait()
        result = dict(module=name, exit_code=code, seconds=round(time.monotonic()-start, 2),
                      peak_bytes=peak, minimum_available_bytes=minimum, stop_reason=stop,
                      log=str(log))
        records.append(result)
        (build / 'reproduction.json').write_text(json.dumps(records, indent=2), encoding='utf-8')
        print(json.dumps(result), flush=True)
        if code != 0 or stop:
            raise RuntimeError(f'Compilation failed; inspect {log}')

    for name in MODULES[:2]:
        run(name, BUNDLE / 'lib' / (name + '.lean'), build / (name + '.olean'))
    probe = build / 'PrerequisitesProbe.lean'
    probe.write_text('import OMAStatements.S_oeis_a279732\n'
                     'import OMAReductions.R_oeis_a279732_R1\n'
                     '#check OMA.S_oeis_a279732.a\n#check OMA.R_oeis_a279732_R1.H2\n', encoding='utf-8')
    deps = subprocess.check_output([lean, '--deps', str(probe)], cwd=project, env=env, text=True)
    paths = {os.path.normcase(str(Path(line.strip()).resolve())) for line in deps.splitlines() if line.strip()}
    expected = [build / (name + '.olean') for name in MODULES[:2]]
    if not all(os.path.normcase(str(p.resolve())) in paths for p in expected):
        raise RuntimeError('Probe imported a prerequisite outside the independent build directory')
    (build / 'prerequisite-imports.json').write_text(json.dumps(
        dict(expected=list(map(str, expected)), actual=deps.splitlines(), verified=True), indent=2), encoding='utf-8')
    # This source is intentionally outside lib and has no output module.
    run('PrerequisitesProbe', probe)
    if not args.dependencies_only:
        for name in MODULES[2:]:
            run(name, BUNDLE / 'lib' / (name + '.lean'), build / (name + '.olean'))
    return 0


if __name__ == '__main__':
    sys.exit(main())
