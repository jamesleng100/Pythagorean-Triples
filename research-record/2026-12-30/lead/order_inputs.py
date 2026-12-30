# Generate finite sets from the 3rd and 2nd order certificates.
from pathlib import Path
from math import prod
from collections import Counter
import sys
import random
from functools import lru_cache
import subprocess
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def fac(x):
    ans = Counter()
    p = 2
    while p*p <= x:
        while x % p == 0:
            ans[p] += 1
            x //= p
        p += 1
    if x > 1:
        ans[x] += 1
    return dict(ans)

def load():
    res=[]
    for file in ['square_thirds.txt','square_frequency.txt']:
        y=Path('checks',file)
        for line in y.read_text().splitlines()[2:]:
            row=tuple(map(int,line.split()[:3]))
            if row not in res:res.append(row)
    return res

def make(n=25,k=4,start=None,method=0,verbose=False):
    if start is None:start=load()
    S=[set(p for x in t for p,a in fac(int(x)).items() if a) for t in start]
    top=[];group=set().union(*S)
    if method==1:
        P=[int(p) for p in Path('checks/square_thirds.txt').read_text().splitlines()[1].split()][:n]
        group=set(P)
        start=[t for t,U in zip(start,S) if U<=group]
        S=[U for U in S if U<=group]
    W=set(range(len(start)))
    while group:
        if len(group)==n:out=[start[j] for j in sorted(W)]
        deg=Counter(p for j in W for p in S[j])
        q=min(group,key=lambda p:(deg[p],-p))
        group.remove(q);top.insert(0,q)
        W={j for j in W if q not in S[j]}
    P=top[:n]
    if verbose:
        print('primes',P,flush=True)
        r=Counter(max(P.index(p) for n in t for p,a in fac(n).items() if a) for t in out)
        print('counts',len(out),[r[d] for d in range(len(P))],flush=True)
    return P,out
def dat(P,T,W=None):
    if W is None:W=[1]*len(T)
    return f'{len(P)} {len(T)}\n'+' '.join(map(str,P))+'\n'+'\n'.join(' '.join(map(str,[*t,w])) for t,w in zip(T,W))+'\n'

def write(n,k,method=0):
    P,E=make(n,k,method=method,verbose=True)
    Path(f'/tmp/c{n}-{k}-{method}').write_text(dat(P,E))
if __name__=='__main__':
 for n in [17,20,23,24,25,26,27,28,30,32,34,36,38]:
    write(n,4,0)
    write(n,3,0)

