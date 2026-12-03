"""Third-party finite checks; no canonical trajectory and no Lean claim."""
from math import isqrt
from pathlib import Path
import hashlib, json, sys

sys.set_int_max_str_digits(0)
here = Path(__file__).resolve().parent

def weighted_cost(x, d):
    value, weight = 0, d + 1
    while x:
        b = (isqrt(8 * x + 1) - 1) // 2
        value += weight * b
        x -= b * (b + 1) // 2
        weight += 1
    return value

K, D = 888, 12
F = [weighted_cost(x, D) for x in range(K + 1)]
M = max(F)
assert M == 681 and M + D * (D + 1) + 1 <= K
hits = []
for initial in range(K):
    x = initial
    for h in range(M + 1):
        x = K + h - F[x]
        assert x >= 0
        if x >= K:
            assert x == K, (initial, h, x)
            hits.append(h)
            break
    else:
        raise AssertionError(initial)

for q in range(D, 0, -1):
    K, M = K * (K + 3) // 2, q * K + M
T = K * (K + 1) // 2
H = isqrt(32 * K)
H += H * H < 32 * K
out = dict(
    date='2026-12-03', seed=dict(d=D, k=888, maximum=681, initial_states=888,
        all_first_crossings_equal=True, largest_hit_offset=max(hits)),
    block=dict(expression='g^12(888)', index_digits=len(str(K)),
        start_time_digits=len(str(T)), generic_width_digits=len(str(H)),
        transported_width_digits=len(str(M)),
        index_sha256=hashlib.sha256(str(K).encode()).hexdigest()),
    scope='Integer arithmetic plus source review, not Lean and not infinitely many seeds.')
here.joinpath('relecture-controle.json').write_text(json.dumps(out, indent=2)+'\n')
print(json.dumps(out, indent=2))
