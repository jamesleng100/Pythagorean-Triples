from apduals import *
from scipy.linalg import qr
import os, ast
def choose(U):
 codes=[]
 for g in D4:
  Y=[mat(g,x) for x in U.V];d=min(U.V)-min(Y)
  if set(u+d for u in Y)==U.S:codes.append(U.project([u+d for u in Y]))
 w=np.vstack(codes).T
 i=np.nonzero(U.v==np.min(w,axis=1))[0]
 I=np.searchsorted(U.v,w[i])
 print('orbits',I.shape,flush=True)
 return I
def choosebl(MM,many=0):
 BL=set()
 for k in (4,6,10):
  st=[s for s in open('/tmp/pt_d'+str(k)) if s.startswith('[(')][0]
  for i,A in ast.literal_eval(st):
   BL.add((i,tuple(A)))
 if many:
  R,n,rows,metas,FC=MM
  for i,F in enumerate(FC):
   h,j,P,src,dst,width,SS,TT=F
   terms=[m for m in range(1,width) if m.bit_count()>1 and ((src&m)==m).any()]
   for k in (1,2,3):
    if k>many:break
    for A in it.combinations(terms,k):
     if all(a&b not in [a,b] for a,b in it.combinations(A,2)):
      BL.add((i,A))
 return sorted(BL)
def minsolve(MM,Blist,order=4,save='/tmp/pt_X',rounds=1,seed=0):
 R,n,rows,metas,FC=MM
 for U in R:U.v=np.arange(1<<len(U.V))
 metas=[(h,C,O,R[h].all(C)) for h,C,O,w in metas]
 Q=[choose(U) for U in R]
 norm=math.lcm(*[len(z[0]) for z in Q])
 hs=np.cumsum([0]+[len(z) for z in Q]);n=hs[-1]
 def term(h,w):
  v=np.zeros(n,np.int64)
  v[hs[h]:hs[h+1]]=np.sum(w[Q[h]],axis=1)*(norm//len(Q[h][0]))
  return v
 base=3*term(0,np.ones_like(R[0].v))-5*term(0,R[0].all([0]))
 ztags=[];V=[];wt=[]
 def add(tag,v,weight):ztags.append(tag);V.append(v);wt.append(weight)
 # Monomial differences
 for B,M in rows.items():
  if len(B)>order:continue
  T=[];cache=set()
  for idx in M:
   h,C,_,w=metas[idx]
   v=term(h,w);k=tuple(v)
   if k in cache:continue
   cache.add(k);T.append((h,C,v))
  if len(T)<2:continue
  if len(T)>7:
   pairs=[(i%len(T), j%len(T)) for i,j in it.combinations(range(len(T)),2) if i==0 or j-i==1]
  else:pairs=list(it.combinations(range(len(T)),2))
  for i,j in pairs:
   h0,C0,v0=T[i];h1,C1,v1=T[j]
   add(['p',h0,C0,h1,C1],v0-v1,.0005*(1+.2*len(B)))
   add(['p',h1,C1,h0,C0],v1-v0,.0005*(1+.2*len(B)))
 cache=set()
 for i,A in Blist:
  h,j,P,src,dst,width,SS,TT=FC[i]
  dst=R[h].project(P);src=dst&R[h].project([p+j for p in P])
  vals=np.zeros(width,int)
  for m in A:vals[(np.arange(width)&m)==m]=1
  k=vals[src]-vals[width-1-dst]
  if k.max()<=0:continue
  v=term(h,k);ix=v.tobytes()
  if v.max()<=0 or ix in cache:continue
  cache.add(ix)
  blocks=[subset(P,m) for m in A]
  add(['i',h,j,blocks],v,len(set().union(*blocks)))
 add(['b'],term(1,sum(R[1].all(edge) for edge in edges_on(R[1].S))),4.)
 add(['z'],np.zeros(n,np.int64),0.)
 M=np.array(V).T;cost=np.array(wt)
 # Aggregate score on three consecutive arrays. All 5-by-3 patterns.
 z=np.arange(32768)
 idx3=[np.sum([(((z>>(i+j*5+k))&1)<<(i+j*3)) for i in range(3) for j in range(3)],axis=0) for k in range(3)]
 I=np.full(512,-1)
 for i,o in enumerate(Q[0]):I[o]=i
 assert min(I)>=0
 inds=np.sort(np.column_stack([I[h] for h in idx3]),axis=1)
 outnum=np.sum([(z>>(i+5))&1 for i in range(5)],axis=0)
 inds=np.unique(inds[outnum!=3],axis=0)
 N=int(sys.argv[5])
 if N:
  base=N*base
  cost[-1]=.001
 else:
  cost*=0.00001
  cost[-1]=-1
 def mk(ids):
  u=inds[ids]
  test=M[u[:,0]]+M[u[:,1]]+M[u[:,2]]
  rhs=base[u[:,0]]+base[u[:,1]]+base[u[:,2]]
  if not N:test[:,-1]=-norm
  else:rhs-=norm
  return np.vstack([M,test]),np.r_[base,rhs]
 print('inds',inds.shape)
 
 print('M',M.shape,len(cache),norm,flush=True)
 opts=dict(primal_feasibility_tolerance=1e-8,dual_feasibility_tolerance=1e-8)
 if seed:cost*=np.random.default_rng(seed).uniform(.9,1.1,size=len(cost))
 for rr in range(rounds):
  ids=set(range(0,len(inds),75))
  while True:
   V_,B_=mk(sorted(ids));sol=linprog(cost,-V_,B_,method='highs',options=opts)
   if not sol.success:break
   scores=M@sol.x+base
   vals=scores[inds].sum(axis=1)
   amount=norm if N else norm*sol.x[-1]
   new=[i for i in np.argsort(vals) if vals[i]<amount-1e-7 and i not in ids][:90]
   print('step',len(ids),min(vals),amount,sol.fun,flush=True)
   if not new:break
   ids.update(new)
  if not N:return
  M=V_;base=B_
  if not sol.success:print(sol.message);break
  X=sol.x
  keep=np.where(X>1e-7)[0];m=len(keep)
  print('active',rr,m,'obj',sol.fun,'max error',min(M@X+base),flush=True)
  # exact reconstruction
  if rr>=0:
   from sympy import Matrix,ZZ
   A=M[:,keep];tight=np.where(M@X+base<=5e-7)[0];q,r,piv=qr(A[tight].T,pivoting=True,mode='economic')
   piv=tight[piv[:m]]
   if min(np.abs(np.diag(r[:,:m])))>=1e-8:
    from sympy.polys.matrices import DomainMatrix
    AA=DomainMatrix.from_list(A[piv].tolist(),ZZ);BB=DomainMatrix.from_list((-base[piv,None]).tolist(),ZZ)
    y,d=AA.solve_den(BB,method='rref')
    y=np.array([int(t[0]) for t in y.to_list()],object);d=int(d)
    if d<0:y=-y;d=-d
    scale=math.gcd(d,*y)
    d//=scale;y//=scale
    vals=A.astype(object)@y+base.astype(object)*d
    if min(y)>=0 and min(vals)>=0:
     print('verified',m,d,scale,flush=True)
     T=[(ztags[idx],int(w)) for idx,w in zip(keep,y)]
     if save:
      with open(save+str(rr)+'.json','w') as of:json.dump(dict(den=d*N,stab=d,shapes=[U.V for U in R],terms=T),of)
     if False:
      for tag,w in T:
       if tag[0]=='p':print(w,tag[1],pr(tag[2]),'-',tag[3],pr(tag[4]))
       else:print(w,tag[1],'along',fmt(tag[2]),'|'.join(pr(c) for c in tag[3]))
    else:print('failed',min(y),min(vals))
   else:print('rank issue')
  cost=np.array(wt)*0.7+0.1/(X+.008)**.88
 return sol
if __name__=='__main__':
 mode,iterations,k,seed=map(int,sys.argv[1:5])
 L=[rect(3,3),sheet(2,rect())]
 MM=make(L,order=k)
 BL=choosebl(MM,mode)
 minsolve(MM,BL,k,save='/tmp/pt_G'+sys.argv[5]+'_%d_%d_%d_'%(mode,k,seed),rounds=iterations,seed=seed)
