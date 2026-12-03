"""Independent finite enumeration and terminal-state transport, no orbit up to J."""
from collections import Counter
from datetime import datetime, timezone
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys

sys.set_int_max_str_digits(0)
here = Path(__file__).resolve().parent

@lru_cache(None)
def ac(x):
    if x == 0:
        return 0, 0
    b = (isqrt(8*x+1)-1)//2
    u = x-b*(b+1)//2
    assert 0 <= u <= b
    a, c = ac(u)
    return b+a, b+c+a

def f(d, x):
    a, c = ac(x)
    return c+d*a

observations = {492: Counter(), 493: Counter(), 494: Counter()}
hits = Counter()
for initial in range(1, 888):
    x = initial
    for h in range(682):
        assert 0 < x < 888
        if h in observations:
            observations[h][x] += 1
        cost = f(12, x)
        if cost <= h:
            assert cost == h
            hits[(h, x)] += 1
            assert 888+h-cost == 888
            break
        x = 888+h-cost
    else:
        raise AssertionError(('no hit', initial))
assert hits == {(494, 741): 887}
assert observations[492] == {788: 887}
assert observations[493] == {800: 887}
assert observations[494] == {741: 887}

k, h, terminal = 888, 494, 741
stages = []
for d in range(12, -1, -1):
    assert k-terminal == 147
    assert f(d, terminal) == h
    stages.append({'weight': d, 'boundary_digits': len(str(k)),
                   'offset_digits': len(str(h)), 'terminal_digits': len(str(terminal)),
                   'deficit': k-terminal,
                   'terminal_sha256_ascii': sha256(str(terminal).encode('ascii')).hexdigest()})
    if d:
        triangular = k*(k+1)//2
        k, h, terminal = triangular+k, d*k+h, triangular+terminal

j = k*(k+1)//2+h
assert str(j) == (here/'rang-exact-decimal.txt').read_text(encoding='ascii')
assert terminal == k-147
assert j-f(0, terminal) == k*(k+1)//2
digits = str(terminal).encode('ascii')
(here/'precedent-exact-decimal.txt').write_bytes(digits)
result = {
    'checkedAtUtc': datetime.now(timezone.utc).isoformat(),
    'claim': 'r(J-1) = liftMany 12 888 - 147',
    'status': 'independent finite computation plus paper transport; not Lean-checked',
    'initialStates': 887,
    'terminal': {'offset': 494, 'state': 741, 'weightedCost': f(12,741)},
    'indexCorrection': 'x_493=800; x_494=741; x_495=888 is the crossing update, outside the bounded trajectory.',
    'observations': {str(i):dict(v) for i,v in observations.items()},
    'transportStages': stages,
    'previousRemainderDecimal': {
        'file': 'precedent-exact-decimal.txt',
        'digits': len(digits),
        'sha256_ascii_no_newline': sha256(digits).hexdigest(),
        'first32': digits[:32].decode(), 'last32': digits[-32:].decode()
    },
    'scope': 'Finite enumeration of all base states and exact algebraic transports; no direct enumeration of the canonical orbit to J, no proof of infinitely many zeros.',
    'script_sha256': sha256(Path(__file__).read_bytes()).hexdigest()
}
(here/'precedent-exact.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps(result,ensure_ascii=False,indent=2))
