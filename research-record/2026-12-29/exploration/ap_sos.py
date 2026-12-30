from ap_corestats import *
import itertools as it
from time import perf_counter
from math import gcd
import scipy.linalg as la
import os
def pairs(t):
 x,z,y=sorted(t)
 return [(x,z),(x,y),(z,y)]
def fractions(t):
 return tuple((x//g,y//g) for x,y in pairs(t) for g in [gcd(int(x),int(y))])
def setup(E,V=None,more=(),verbose=True,relax=False):
 # linear projection onto symmetric Toeplitz and S_t=-s
 if V is None: V=np.unique(E)
 n=len(V);ii,jj=np.triu_indices(n,1)
 x=V[ii];y=V[jj]
 h=np.gcd(x,y); x=x//h;y=y//h
 u=V[-1]+1
 q,ix=np.unique(x*u+y,return_inverse=True)
 cnt=np.bincount(ix); l=len(q)
 target=set(tuple((a*u+b) for a,b in fractions(t)) for t in E)
 for t in more:
  fh=tuple((a*u+b) for a,b in fractions(t))
  at=np.searchsorted(q,fh)
  if max(at)<l and np.array_equal(q[at],fh):target.add(fh)
 R=np.searchsorted(q,np.array(sorted(target)))
 assert (q[R]==np.array(sorted(target))).all()
 allratio,app=np.unique(R.flatten(),return_counts=True)
 inc=np.zeros((len(allratio),len(R)))
 for j,r in enumerate(R):
  for z in r: inc[np.searchsorted(allratio,z),j]+=1
 C=inc/cnt[allratio,None]
 B=C@la.pinv(inc.T@C)
 if verbose:print('vertices pairs shapes',n,l,len(target),len(allratio),'overlap',app.max(),'ind',np.sum(cnt>1),flush=True)
 def project(G,s):
  av=np.bincount(ix,weights=G[ii,jj])/cnt
  if relax:raise ValueError()
  av[allratio]-=B@(inc.T@av[allratio]+s)
  O=np.eye(n)
  O[ii,jj]=av[ix]
  O[jj,ii]=O[ii,jj]
  return O
 return project
def run(E,s,steps=120,verbose=True,V=None,save=None):
 if V is None:V=np.unique(E)
 n=len(V);project=setup(E,V,verbose=verbose)
 X=np.eye(n)
 t0=perf_counter()
 for i in range(steps):
  Y=project(X,s)
  Z=2*Y-X
  D,Q=la.eigh(Z,overwrite_a=True,check_finite=False)
  m=np.sum(D<0)
  # rotate about affine space, project onto cone
  if m<n//2:W=2*Y-X-(Q[:,:m]*D[:m])@Q[:,:m].T
  else:W=(Q[:,m:]*D[m:])@Q[:,m:].T
  X+=1.5*(W-Y)
  crit=la.norm(W-Y)/np.sqrt(n)
  if verbose and (i<10 or i%25==24 or i==steps-1):
   print(i+1,crit,D[0],D[-1],m,la.norm(X),perf_counter()-t0,flush=True)
  if crit<1e-6:break
 if save:np.savez(save,X=X,V=V,Y=Y,W=W,E=E)
 return crit
if __name__=='__main__':
 N,P,d=map(int,sys.argv[1:4])
 E=core(hyper2(N,P),d)
 s=float(sys.argv[4])
 run(E,s,int(sys.argv[5]),save='/tmp/pt_sdp_'+str(N))

