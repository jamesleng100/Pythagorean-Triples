from pathlib import Path
s=Path(__file__).with_name("apgridcost.py").read_text()
s=s[:s.index(' add([\'z\']')]+r'''
 add(['scale'],base.copy(),0.)
 M=np.array(V).T;cost=np.array(wt)
 z=np.arange(32768)
 idx3=[np.sum([(((z>>(i+j*5+k))&1)<<(i+j*3)) for i in range(3) for j in range(3)],axis=0) for k in range(3)]
 I=np.full(512,-1)
 for i,o in enumerate(Q[0]):I[o]=i
 assert min(I)>=0
 inds=np.sort(np.column_stack([I[h] for h in idx3]),axis=1)
 outnum=np.sum([(z>>(i+5))&1 for i in range(5)],axis=0)
 r=np.column_stack([inds,(outnum<3).astype(int)]);r=np.unique(r,axis=0)
 inds=r[:,:3]; yy=r[:,-1]*norm
 print('M',M.shape,'inds',inds.shape)
 N=int(sys.argv[5])
 cost=cost*(1. if N else 0.000001)
 cost[-1]=0 if N else 1
 def mk(ids):
  u=inds[ids]
  test=M[u[:,0]]+M[u[:,1]]+M[u[:,2]]
  rhs=-yy[ids]
  x0=0 if len(sys.argv)>6 else int(hs[1])
  Z=np.vstack([M[x0:],test]); L=np.r_[np.zeros(n-x0,np.int64),rhs]
  if N:
   L+=N*Z[:,-1]; Z[:,-1]=0
  return Z,L
 opts=dict(primal_feasibility_tolerance=1e-8,dual_feasibility_tolerance=1e-8)
 ids=set(range(0,len(inds),55))
 for rr in range(rounds):
  while True:
   V_,B_=mk(sorted(ids));sol=linprog(cost,-V_,B_,method='highs',options=opts)
   if not sol.success:print(sol.message);return
   X=sol.x
   scores=M@sol.x+M[:,-1]*N
   vals=scores[inds].sum(axis=1)-yy
   new=[i for i in np.argsort(vals) if vals[i]<-1e-7 and i not in ids][:170]
   print('step',len(ids),min(vals),sol.x[-1],sol.fun,flush=True)
   if not new:break
   ids.update(new)
  Mg=V_;base=B_
  if not N:return
  X=sol.x
  keep=np.where(X>1e-7)[0];m=len(keep)
  print('active',rr,m,'obj',sol.fun,'max error',min(Mg@X+base),flush=True)
''' + s[s.index('  # exact reconstruction'):].replace("A=M[:,keep];tight=np.where(M@X+base","A=Mg[:,keep];tight=np.where(Mg@X+base").replace("cost=np.array(wt)*0.7+0.1/(X+.008)**.88","cost=np.array(wt)*0.7+0.1/(X+.008)**.88").replace("'/tmp/pt_G'","'/tmp/pt_L'")
exec(s)
