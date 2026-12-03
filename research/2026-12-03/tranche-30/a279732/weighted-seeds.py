"""Bounded weighted cost probes. No canonical prefix or growing block scan."""
from math import isqrt
from pathlib import Path
import json,time

def tri(k):return k*(k+1)//2

def digits(x):
    a=c=0;weight=1
    while x:
        b=(isqrt(8*x+1)-1)//2
        a+=b;c+=weight*b;x-=tri(b);weight+=1
    return a,c

max_d=12
limit=16*(max_d+2)**2+300
ac=[digits(x) for x in range(limit+1)]

def test(k,d,F):
    maximum=max(F[:k+1])
    if maximum+d*(d+1)+1>k:return None
    # Necessary one-input test, only as a short-circuit for a negative result.
    x=k-F[k-1]
    for h in range(1,maximum+1):
        x=k+h-F[x]
        if x>k:return False
        if x==k:break
    else:raise AssertionError('No crossing')
    states={k-F[x] for x in range(1,k)}
    hits=[]
    for h in range(1,maximum+1):
        nxt=set();count=0
        for x in states:
            v=k+h-F[x]
            if v>k:return False
            if v==k:count+=1
            else:nxt.add(v)
        if count:hits.append(h)
        states=nxt
        if not states:
            return dict(k=k,d=d,max_cost=maximum,
                        transfer_margin=k-maximum-d*(d+1)-1,
                        hit_offsets=hits)
    raise AssertionError('No complete crossing')

started=time.perf_counter();rows=[]
for d in range(1,max_d+1):
    F=[c+d*a for a,c in ac]
    candidates=[]
    for scale in [4,8,12,16]:
        center=scale*(d+2)**2
        candidates.extend(range(center,center+300))
    tested=0;found=[]
    for k in sorted(set(candidates)):
        out=test(k,d,F)
        if out is not None:tested+=1
        if isinstance(out,dict):
            found.append(out)
            if len(found)==3:break
    rows.append(dict(d=d,tested=tested,seeds=found))
out=dict(elapsed_seconds=time.perf_counter()-started,
         max_weight=max_d,max_table=limit,rows=rows)
Path(__file__).with_suffix('.json').write_text(
    json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps(out,ensure_ascii=False,indent=2))
