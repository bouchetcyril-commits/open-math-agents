"""Reconstruire le rang symbolique et tester la formule sur de petits blocs indépendants."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys

root=Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)
def tri(k):
    return k*(k+1)//2
def rank(t):
    return (isqrt(8*t+1)-1)//2
def rem(t):
    return t-tri(rank(t))
def cost(d,x):
    total=0
    while x:
        b=rank(x)
        total+=(d+1)*b
        x-=tri(b)
        d+=1
    return total
def positive_offsets(d,k):
    f=[cost(d,x) for x in range(k+1)]
    m=max(f)
    if m+d*(d+1)+1>k:
        return None
    counts=Counter()
    for initial in range(1,k):
        x=initial
        for h in range(m+1):
            x=k+h-f[x]
            assert x>=0
            if x>=k:
                if x>k:
                    return None
                counts[h]+=1
                break
        else:
            raise AssertionError(initial)
    return m,counts
def lift(d,k,h):
    for q in range(d,0,-1):
        k,h=tri(k)+k,q*k+h
    return k,h
def canonical(stop):
    r=0
    costs=[cost(0,x) for x in range(rank(stop)+2)]
    for j in range(1,stop+1):
        r=rem(j-costs[r])
        yield r
examples=[]
for k in range(6,220):
    found=positive_offsets(1,k)
    if found is None or len(found[1])!=1:continue
    H=next(iter(found[1]))
    B,h=lift(1,k,H)
    if B<40:continue
    start=tri(B)
    j=start+h
    examples.append(dict(base=k,offset_base=H,bloc=B,offset=h,rang=j))
    if len(examples)==3:break
assert len(examples)==3
observe={t for ex in examples for t in (tri(ex['bloc'])-1,ex['rang']-1,ex['rang'],ex['rang']+1)}
obs={}
for t,r in enumerate(canonical(max(observe)),1):
    if t in observe:obs[t]=r
for ex in examples:
    j=ex['rang']
    at=tri(ex['bloc'])-1
    ex['observation']={k:obs[k] for k in (at,j-1,j,j+1)}
    assert obs[at]>0 and obs[j]==0
m,counts=positive_offsets(12,888)
assert m==681 and counts=={494:887}
B,H=lift(12,888,494)
J=tri(B)+H
assert 0<H<B
digits=str(J)
out=dict(date='2026-12-03',graine=dict(d=12,K=888,maximum=m,franchissements_positifs=counts),
         iterations=12,premiers_chiffres=digits[:32],derniers_chiffres=digits[-32:],nombre_de_chiffres=len(digits),
         sha256_chiffres_ascii_sans_fin_de_ligne=sha256(digits.encode()).hexdigest(),
         longueur_decalage=len(str(H)),controles_canoniques=examples)
(root/'rang-exact.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
(root/'rang-exact-decimal.txt').write_bytes(digits.encode())
print(json.dumps(out,ensure_ascii=False))
