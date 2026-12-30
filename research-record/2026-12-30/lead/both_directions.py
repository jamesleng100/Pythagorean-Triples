"""Generate forward and reciprocal square-progression triples of rationals.
Run from this file's directory. The height is numerator times denominator.
The reciprocal constraints apply to invariant two-colour avoidance only.
"""
from math import gcd, isqrt
from itertools import product
from functools import lru_cache
import sys
import numpy as np
from scipy.sparse import coo_matrix

def primitive(M):
    for m in range(2,isqrt(M)+1):
        for n in range(1+m%2,min(m,isqrt(M-m*m)+1),2):
            if gcd(m,n)==1:
                yield abs(m*m-2*m*n-n*n),m*m+2*m*n-n*n,m*m+n*n

@lru_cache(None)
def factors(x):
    D=[1]
    i=3
    while i*i<=x:
        if x%i==0:
            L=len(D)
            k=1
            while x%i==0:
                x//=i;k*=i
                D.extend(k*c for c in D[:L])
        i+=2
    if x>1:D.extend(x*c for c in D[:])
    return D

def pairs(M,P):
    N=[1]
    for p in range(5,min(M,P)+1,2):
        if p%8==3 or len(factors(p))>2:continue
        for a in N:
            if a*p<=M:N.append(a*p)
    N.sort()
    for a in N:
        for b in N:
            if a*b>M:break
            if gcd(a,b)==1:yield a*b,a,b

def graph(M,P=10**10,reverse=True,only_ints=False):
    mult=sorted(pairs(M,P))
    H=M+1
    edges=[]
    for x,y,z in primitive(M):
        if P<M*2 and any(p>P and len(factors(p))==2 for c in [x,y,z] for p in factors(c)):continue
        for i,j,k in product(factors(x),factors(y),factors(z)):
            u,v,w=x//i,y//j,z//k
            d,e,f=j*k,i*k,i*j
            h=max(u*d,v*e,w*f)
            if h>M:continue
            if only_ints and max(d,e,f)!=1: continue
            for C,a,b in mult:
                if C*h>M:break
                if only_ints and b!=1:continue
                if gcd(a,i*j*k)>1 or gcd(b,u*v*w)>1:continue
                A=a*H
                edges.append((u*A+b*d,v*A+b*e,w*A+b*f))
                if reverse and (not only_ints or max(u,v,w)*a==1):
                    B=b*H
                    edges.append((u*a+B*d,v*a+B*e,w*a+B*f))
    return np.array(edges,dtype=np.int64).reshape(-1,3)

def internal(E):
    V,index=np.unique(E.ravel(),return_inverse=True)
    return V,index.reshape(-1,3)
def core(E,d):
    while E.size:
        V,I=internal(E)
        deg=np.bincount(I.ravel())
        mask=np.all(deg[I]>=d,axis=1)
        if mask.all():break
        E=E[mask]
    return E

def report(E):
    d=1
    while E.size:
        V,I=internal(E)
        print('degree',d,'vertices',len(V),'edges',len(E),'ratio',round(len(E)/len(V),3),flush=True)
        d+=1;E=core(E,d)
if __name__=='__main__':
 for x in sys.argv[1:]:
    M=int(x)
    print('H',M,flush=True); report(graph(M))
