import numpy as np,sys,itertools
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
n=int(sys.argv[1]);tri=(len(sys.argv)==2 or sys.argv[2]=='tri')
P=[(x,y) for x in range(n+1) for y in range(n+1) if x+y<=n] if tri else [(x,y) for x in range(-n,n+1) for y in range(-n,n+1) if abs(x+y)<=n]
P=sorted(P,key=lambda z:(sum(z),z));Q={p:i for i,p in enumerate(P)}
def ad(p,q):return (p[0]+q[0],p[1]+q[1])
def neg(p):return (-p[0],-p[1])
def sub(p,q):return ad(p,neg(q))
def occ(bits,ijk):return sum(v*((bits>>Q[u])&1) for u,v in ijk)
def binary(P):return sum(1<<Q[p] for p in P)
F=[binary([p,ad(p,(1,0)),ad(p,(0,1))]) for p in P if ad(p,(1,0)) in P and ad(p,(0,1)) in P]
def gen():
 W=np.array([0],dtype=np.int64)
 for i in range(len(P)):
  X=W+(1<<i)
  for f in F:
   if f.bit_length()==i+1:X=X[(X&f)!=f]
  W=np.r_[W,X]
 return W
W=gen();print(len(P),len(W),flush=True)
SH=[(1,0),(0,1),(1,-1)]
A=[];J=[];X=[];r=0
for h in SH:
 S=[p for p in P if ad(p,h) in Q]
 a=sum(((W>>Q[p])&1)<<j for j,p in enumerate(S));b=sum(((W>>Q[ad(p,h)])&1)<<j for j,p in enumerate(S))
 I=np.where(a!=b)[0]
 _,idx=np.unique(np.r_[a[I],b[I]],return_inverse=True)
 A.append(r+idx);J.append(np.r_[I,I]);X.append(np.r_[np.ones(len(I)),-np.ones(len(I))]);r+=idx.max()+1
print('r',r,flush=True)
def w(p):return (W>>Q[p])&1
def d(p):
 z=next(x for x in P if ad(x,p) in Q);return .5*(w(z)!=w(ad(z,p)))
a=w((0,0))
e,f,g=[d(p) for p in SH];s,t,u=[d(p) for p in [(1,1),(2,-1),(-1,2)]]
b=2-3*a
delta=2*(e+f+g)-3*a
if len(sys.argv)>3 and sys.argv[3]=='δ': L=[np.ones(len(W)),11*a,s-b,delta];rhs=[1,7,0,0]
else:L=[np.ones(len(W)),11*a,s-b];rhs=[1,7,0]
for y in L:
 I=np.where(y!=0)[0];A.append(np.full(len(I),r));J.append(I);X.append(y[I]);r+=1
A=coo_matrix((np.concatenate(X),(np.concatenate(A),np.concatenate(J))),shape=(r,len(W))).tocsr(); B=np.zeros(r);B[-len(L):]=rhs
def solve(c):
 res=linprog(c,A_eq=A,b_eq=B,options={'time_limit':60})
 if res.success:
  print([str(Fraction(round(y@res.x*11,7)).limit_denominator(1000)) for y in [delta,e,f,g,s,t,u,d((2,0)),d((0,2)),d((2,-2))]],flush=True)
  return True
 print(res.message,flush=True);return False
for c in [delta,-delta,e,-e,g,-g,t+u,-t-u]:
 if not solve(c):break
