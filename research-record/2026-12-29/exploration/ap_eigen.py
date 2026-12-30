import sys
import numpy as np
import scipy.sparse as sp, scipy.sparse.linalg as sla
from math import gcd,isqrt
from collections import defaultdict
from APsearch import triples,primes
def hyper(L,N,limit=0,odd=True):
 pp=[p for p in primes(L) if p%8!=3 and p%2 and p<=N]
 elems=[1]
 for p in pp:
  for x in elems:
   if x*p<=N:elems.append(x*p)
 elems.sort()
 v=set(elems)
 print("vertices",len(elems),flush=True)
 if N>2e6:
  ts=[tuple(map(int,l.strip().split()[1:])) for l in open("/tmp/APsorted") if int(l.split()[0])<=L]
 else:ts=triples(N)
 e=[]
 for x,y,z in ts:
  if x in v and y in v and z in v:
   for a in elems:
    if a*y>N:break
    e.append([a*x,a*y,a*z])
 return np.array(e,dtype=int)
def mat(E):
 V,vi=np.unique(E.flatten(),return_inverse=True)
 R=sp.coo_matrix((np.ones(vi.size),(vi,np.arange(vi.size)//E.shape[1])),shape=(len(V),len(E))).tocsr()
 return V,R
def core(e,d):
 while len(e):
  V,R=mat(e)
  deg=np.array(R.sum(1)).ravel()
  k=(R.T@(deg<d).astype(float)).ravel()==0
  if k.all():return e
  e=e[k]
 return e
def eig(e):
 V,R=mat(e);D=np.array(R.sum(1)).ravel()**-.5
 Q=sp.diags(D)@R
 Q=Q@Q.T
 try:
  l,u=sla.eigsh(Q,k=2,which='SA',tol=0.0001,maxiter=500)
  return l
 except:return np.array([0,0])
if __name__=='__main__':
 e=hyper(*map(int,sys.argv[1:]))
 d=1
 while len(e):
  V,R=mat(e)
  print(d,len(e),len(V),3*len(e)/len(V),eig(e),flush=True)
  d+=1;e=core(e,d)

