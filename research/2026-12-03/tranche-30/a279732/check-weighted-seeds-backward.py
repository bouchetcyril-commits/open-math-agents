"""Independent backward verification of weighted forcing certificates."""
from pathlib import Path
from math import isqrt
import json,time,sys,hashlib

here=Path(__file__).resolve().parent
source=json.loads((here/'weighted-seeds.json').read_text(encoding='utf-8'))
tests=[s for row in source['rows'] for s in row['seeds']]
tests += [dict(k=6215,d=0),dict(k=8127,d=1),dict(k=5252,d=2)]
limit=max(s['k'] for s in tests)
A=[0]*(limit+1);C=A.copy()
for x in range(1,limit+1):
    b=(isqrt(8*x+1)-1)//2;u=x-b*(b+1)//2
    A[x]=b+A[u];C[x]=b+C[u]+A[u]

started=time.perf_counter();verified=[]
for seed in tests:
    k=seed['k'];d=seed['d'];F=[C[x]+d*A[x] for x in range(k+1)]
    maximum=max(F);assert maximum<k
    safe=bytearray(k)
    # safe[x] at each pass records correctness starting from x at time h-1.
    for h in range(maximum,-1,-1):
        new=bytearray(k)
        for x in range(k):
            v=k+h-F[x]
            if v==k or (0<=v<k and safe[v]):new[x]=1
        safe=new
    assert all(safe),(d,k,[i for i,x in enumerate(safe) if not x][:10])
    if 'max_cost' in seed:assert maximum==seed['max_cost']
    verified.append(dict(d=d,k=k,max_cost=maximum,all_initial_states_safe=True))

# The huge index is represented symbolically in the proof. Computing its
# digit length and digest does not involve traversing any recurrence prefix.
sys.set_int_max_str_digits(0)
large=888
for _ in range(12):large=(large+1)*(large+2)//2-1
digits=str(large);lower=large*(large+1)//2
out=dict(elapsed_seconds=time.perf_counter()-started,
         method='Recursive A,C costs plus backward safe-state dynamic programming.',
         verified=verified,
         large_block=dict(expression='g^12(888), g(K)=(K+1)(K+2)/2-1',
             decimal_digits=len(digits),sha256_decimal=hashlib.sha256(digits.encode()).hexdigest(),
             lower_time_decimal_digits=len(str(lower))))
(here/'check-weighted-seeds-backward.json').write_text(
    json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps(dict(elapsed_seconds=out['elapsed_seconds'],verified_count=len(verified),
                     large_block=out['large_block']),indent=2))
