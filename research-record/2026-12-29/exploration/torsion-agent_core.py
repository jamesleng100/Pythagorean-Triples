import runpy,sys
globals().update({k:v for k,v in runpy.run_path("exploration/torsion-agent-sq.py").items() if k not in ["__name__","__file__"]})
from collections import Counter,deque
import numpy as np
def graph(H):
 T=list(triples(H,None))
 B=np.array([(k*x,k*y,k*z) for x,y,z in T for k in range(1,H//y+1,2)],dtype=np.int32)
 return B
def core(B,mindeg):
 seen=set()
 while True:
  deg=np.bincount(B.flatten())
  S=(deg[B].min(1)>=mindeg)
  if S.all() or not S.any():break
  B=B[S]
 return B[S]
if __name__=='__main__':
 for s in sys.argv[1:]:
  H=int(s)
  U=graph(H)
  print(H,len(U))
  for k in range(1,40):
   U=core(U,k)
   if len(U)==0:break
   d=np.bincount(U.flatten())
   print(k,len(U),sum(d>0),np.mean(d[d>0]),np.max(d))
