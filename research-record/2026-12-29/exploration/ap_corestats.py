from math import isqrt,gcd
import numpy as np
from APsearch import triples,primes
from ap_eigen import core, mat, eig
import sys
def hyper2(N,P=10**12):
  r=[True]*(N+1)
  for p in primes(N):
    if p<=P and p%8 in (1,5,7):continue
    for i in range(p,N+1,p):r[i]=False
  V=np.flatnonzero(r)
  E=[]
  for x,y,z in triples(N):
    if y>N or not r[x] or not r[y] or not r[z]:continue
    for k in V[1:]:
      if y*k>N:break
      E.append((k*x,k*y,k*z))
  return np.array(E,int)
if __name__=='__main__':
 for N,P in [(10000,10000),(50000,50000),(300000,300000),(500000,500),(500000,2000)]:
    e=hyper2(N,P);print('init',N,P,len(e),flush=True)
    for d in range(1,30):
      e=core(e,d)
      if len(e)==0:break
      V,R=mat(e)
      print(N,P,d,len(e),len(V),3*len(e)/len(V),eig(e) if d>=3 and len(e)<15000 else '',flush=True)
