from aprectlp import *
from functools import lru_cache
import json
@lru_cache(None)
def orb(P):
 return min(tuple(x-l[0] for x in l) for l in (sorted(mat(g,x) for x in P) for g in D4)) if P else ()
def subset(P,i):
 return tuple(x for j,x in enumerate(P) if i>>j&1)
def pr(L):
 return '('+','.join(map(fmt,L))+')'
def make(L,k=6,order=10,include=None):
 R=[];n=0
 for H in L:
  M=Shape(H,n);R.append(M);n+=len(M.v)
 row=0
 rows={}; Hdata=[]; FC=[]
 metas=[]
 for U in R:
  for l in range(min(order,len(U.V))+1):
   for B in it.combinations(U.V,l):
    vals=U.all(B)
    if vals.max()==0:continue
    O=orb(B)
    rows.setdefault(O,[]).append(len(metas))
    metas.append((R.index(U),B,O,vals))
 seen=[]
 for U in R:
  for j in sorted(edges):
   if j<0:continue
   P=tuple(u for u in U.V if u+j in U.S)
   if len(P)<2:continue
   H=frozenset(P)
   original=True
   for V,l,B in seen:
    if V!=U:continue
    for perm in D4:
     h=mat(perm,j)
     if abs(h)!=l:continue
     A={mat(perm,u)+(h if h<0 else 0) for u in H}
     z=min(A)
     if any({q-z+w for q in A}<=B for w in B):
      original=False;break
    if not original:break
   if not original:continue
   seen.append((U,j,H))
   dst=U.project(P);src=dst&U.project([u+j for u in P])
   # If the whole overlapping vector is forced by avoiding, no need to include.
   width=1<<len(P)
   M=np.array(list(it.product(range(3),repeat=len(P))))
   SS=(M==1)@(1<<np.arange(len(P)))
   TT=(M==2)@(1<<np.arange(len(P)))
   if include is None or len(FC) in include:
    FC.append((R.index(U),j,P,src,dst,width,SS,TT))
   else:FC.append(None)
 print('moments',len(metas),'classes',len(rows))
 for i,z in enumerate(FC):
  if z is not None:
   h,j,P,*_=z
   print(i,h,fmt(j),pr(P))
 return R,n,rows,metas,FC
def coo(x,y,z,r,c):
 x,y,z=[np.concatenate(q) for q in (x,y,z)]
 A=ss.coo_matrix((z,(x,y)),shape=(r,c)).tocsr()
 A.eliminate_zeros();return A
def raw(MM):
 R,n,rows,metas,FC=MM
 r=0; x=[];y=[];z=[]
 x.append(np.zeros(len(R[0].v),int));y.append(R[0].c);z.append(np.ones_like(R[0].v));r+=1
 def add(no,sgn):
  h,B,O,v=metas[no]
  idx=np.where(v)[0]
  x.append(np.full_like(idx,r));y.append(R[h].c[idx]);z.append(np.full_like(idx,sgn))
 for B,Q in rows.items():
  for i in Q[1:]:
   add(Q[0],1);add(i,-1);r+=1
 widths=[]
 for Z in FC:
  if Z is None:widths.append(None);continue
  h,j,P,src,dst,width,SS,TT=Z
  widths.append(r)
  x.extend([r+src,r+width+dst,r+SS,r+width+TT]);y.extend([R[h].c,R[h].c,np.arange(n,n+len(SS)),np.arange(n,n+len(SS))])
  z.extend([np.ones_like(src),np.ones_like(src),-np.ones_like(SS),-np.ones_like(SS)])
  n+=len(SS);r+=2*width
 E=coo(x,y,z,r,n)
 C=np.zeros(n);C[R[0].c]=-R[0].all([0])
 rhs=np.zeros(r);rhs[0]=1
 print('start',E.shape,E.nnz,flush=True)
 res=linprog(C,A_eq=E,b_eq=rhs,method='highs')
 if not res.success:print(res.message);return
 print(-res.fun,Fraction(-res.fun).limit_denominator(),flush=True)
 Blist=[]
 for i,v in enumerate(widths):
  if v is None:continue
  h,j,P,src,dst,width,SS,TT=FC[i]
  # lower bound -a >= -0.6 ; in dual E*lambda <= C, C-E*lambda>=0
  # coefficients on coupled columns = +lambda_S+lambda_T >=0
  # on input -(lambda_S+lambda_T), need expectation <=0
  S=res.eqlin.marginals[v:v+width];T=res.eqlin.marginals[v+width:v+2*width]
  assert np.min(S[SS]+T[TT])>-1e-6
  # replace S by -min T for disjoint. Then S is decreasing, -S increasing.
  W=np.full(width,np.inf);np.minimum.at(W,SS,T[TT])
  levels=sorted(set(round(t,10) for t in W))
  for lev in levels[1:]:
   if lev-levels[0]<1e-7:continue
   F=W>lev-1e-9
   A=[int(i) for i in range(width) if F[i] and all(not F[i^(1<<p)] for p in range(len(P)) if i>>p&1)]
   if len(A)>0:
    Blist.append((i,A))
 print('ineqs',len(Blist))
 return Blist
def l1(MM,Blist,savename='',seed=0):
 R,n,rows,metas,FC=MM
 # k_z freely signed coefficients of local functions whose expectations sum up to 3-5a
 tags=[];x=[];y=[];z=[];H=[];J=[];v=[]
 rhs=[];obj=[]
 rng=np.random.default_rng(seed)
 for B,Q in rows.items():
  target=3 if not B else -5 if len(B)==1 else 0
  if not target and len(Q)<2:continue
  for no in Q:
   h,C,O,vals=metas[no]
   idx=np.where(vals)[0]
   for sign in (1,-1):
    x.append(R[h].c[idx]);y.append(np.full_like(idx,len(tags)));z.append(np.full_like(idx,-sign))
    H.append(len(rhs));J.append(len(tags));v.append(sign)
    tags.append(['m',h,C,sign])
    obj.append((1.0+0.1*len(B)**2)*(rng.uniform(.9,1.1) if seed else 1.0))
  rhs.append(target)
 for i,A in Blist:
  h,j,P,src,dst,width,SS,TT=FC[i]
  vals=np.zeros(width,int)
  for m in A:
   vals[(np.arange(width)&m)==m]=1
  k=vals[src]-vals[width-1-dst]
  idx=np.nonzero(k)[0]
  if k.max()<=0:continue
  x.append(R[h].c[idx]);y.append(np.full_like(idx,len(tags)));z.append(-k[idx])
  tags.append(['i',h,j,[subset(P,m) for m in A]])
  obj.append((1+len(A)**0.6)*(rng.uniform(.9,1.1) if seed else 1))
 U=coo(x,y,z,n,len(tags));E=ss.coo_matrix((v,(H,J)),shape=(len(rhs),len(tags))).tocsr()
 print('L1',E.shape,U.shape,U.nnz,flush=True)
 sol=linprog(obj,U,np.zeros(n),E,rhs,method='highs')
 print(sol.message,sol.fun,flush=True)
 if sol.success:
  d=1;A=[]
  for i,v0 in enumerate(sol.x):
   if v0>1e-8:
    fc=Fraction(v0).limit_denominator(1000000)
    d=math.lcm(d,fc.denominator)
    A.append([tags[i],fc])
  print('support',len(A),'den',d)
  if d>10**10:print('large denominator')
  if savename:
   dump={'shapes':[U.V for U in R],'den':d,'terms':[(T,int(w*d)) for T,w in A]}
   with open(savename+'.json','w') as of:json.dump(dump,of)
  if len(A)<150:
   for (op,h,j,aux),w in A:
    if op=='m':print(h,w*aux, pr(j))
    else:print(h,w,'ineq',fmt(j),','.join(pr(t) for t in aux))
  return sol
if __name__=='__main__':
 k=int(sys.argv[1]);S=rect(2,2)
 L=[rect(3,3),sheet(2,S)]
 MM=make(L,order=k)
 BL=raw(MM)
 if BL:
  print(BL,flush=True)
  Z=l1(MM,BL,'/tmp/pt_D'+str(k))
