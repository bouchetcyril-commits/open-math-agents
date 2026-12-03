"""Search for failures of a generic bounded-cost forcing principle."""
from itertools import product
from pathlib import Path
import json,time

def forced(pattern,k):
    p=len(pattern);mx=max(pattern)
    S={k-v for v in set(pattern)}
    for h in range(1,mx+1):
        N=set()
        for x in S:
            v=k+h-pattern[x%p]
            if v>k:return False
            if v<k:N.add(v)
        S=N
        if not S:return True
    raise AssertionError

started=time.perf_counter();rows=[]
for p in range(2,7):
    for mx in range(2,5):
        count=0;worst=p;counter=None
        for pat in product(range(1,mx+1),repeat=p):
            count+=1
            residues=[k%p for k in range(100*p,101*p) if forced(pat,k)]
            worst=min(worst,len(residues))
            if not residues:
                counter=list(pat);break
        rows.append(dict(period=p,max_cost=mx,patterns=count,
                         min_forcing_residues=worst,counterexample=counter))
out=dict(elapsed_seconds=time.perf_counter()-started,rows=rows)
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
