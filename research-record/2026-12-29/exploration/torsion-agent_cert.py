import runpy
globals().update({k:v for k,v in runpy.run_path("exploration/torsion-agent_const.py").items() if k not in ["__name__","__file__"]})
import scipy.optimize as co
import scipy.sparse as sm
import numpy as np
def cert(M):
 T=sorted([(x*k,y*k,z*k) for x,y,z in triples(M,None) for k in range(1,1+M//y,2)],key=lambda t:t[1])
 alive=set(range(M+1))
 while True:
  A=[t for t in T if all(u in alive for u in t)]
  if not A:raise ValueError()
  deg=np.bincount(np.ravel(A))
  alive2={j for j in range(len(deg)) if deg[j]>=2}
  if alive2==alive:break
  alive=alive2
 T=A
 print(len(T),len(alive),flush=True)
 n=len(T);A=sm.lil_matrix((M+1,n),dtype=float)
 for i,(x,y,z) in enumerate(T):
  A[x,i]=1;A[y,i]=1;A[z,i]=-2;A[0,i]=1
 B=sm.hstack([A,-A],format='csc')
 d=np.zeros(M+1)
 d[0]=1
 ans=co.milp(np.ones(2*n),integrality=np.ones(2*n),constraints=co.LinearConstraint(B,d,d),bounds=co.Bounds(0,10),options={'time_limit':15,'mip_rel_gap':.5})
 print(ans.message,ans.fun)
 if ans.x is None:return
 c=np.round(ans.x[:n]-ans.x[n:]).astype(int)
 assert np.all(A@c==d)
 print([(*t,int(v)) for t,v in zip(T,c) if v])
if __name__=='__main__': cert(int(sys.argv[1]))
