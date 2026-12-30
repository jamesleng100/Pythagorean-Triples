import numpy as np, scipy.sparse as ss
from scipy.optimize import linprog
import itertools as it, sys, time, math, collections
from fractions import Fraction
a,b,c,d,e,f = (50**k for k in range(6))
Tr=[(0,a,c),(0,b,d),(0,a+b,e),(0,a-b,f)]
def fmt(n):
 r=[]
 for i in 'r s q p t u'.split():
  j=(n+25)%50-25;n=(n-j)//50
  if j:r.append(('+' if j==1 else '-' if j==-1 else '%+d'%j)+i)
 return ''.join(r).lstrip('+') or '0'
def d4():
 tab={u:v for x,u,v in Tr}
 tab.update({-u:v-u for x,u,v in Tr})
 for x,y in [(a,b),(b,a)]:
  for r,s in it.product((x,-x),(y,-y)):
   yield (r,s,tab[r],tab[s],tab[r+s],tab[r-s])
def mat(perm,n):
 t=0
 for v in perm:
  j=(n+25)%50-25;n=(n-j)//50;t+=j*v
 return t
D4=list(d4())
edges={v-u for t in Tr for u,v in it.permutations(t,2)}
def each_edge(points):
 for u in points:
  for e in edges:
   if u+e in points:yield u,u+e
def edges_on(points):
 for u in points:
  for t in Tr:
   tri=tuple(u+v for v in t)
   if all(z in points for z in tri):yield tri
class Shape:
 def __init__(self,L,offset):
  self.S=frozenset(L)
  self.V=tuple(sorted(self.S))
  self.index={u:i for i,u in enumerate(self.V)}
  edges=[sum(1<<self.index[x] for x in tri) for tri in edges_on(self.S)]
  v=np.arange(1<<len(self.V))
  for edge in edges:
   v=v[(v&edge)!=edge]
  self.v=v
  self.offset=offset
  self.c=np.arange(offset,offset+len(v))
  print('shape',' '.join(map(fmt,self.V)),len(v),flush=True)
 def project(self,L):
  t=np.zeros_like(self.v)
  for i,x in enumerate(L):
   t+=(self.v>>self.index[x]&1)<<i
  return t
 def all(self,L):
  mask=sum(1<<self.index[x] for x in set(L))
  return ((self.v&mask)==mask).astype(int)
 def none(self,L):
  mask=sum(1<<self.index[x] for x in set(L))
  return ((self.v&mask)==0).astype(int)
 def cap(self,other):
  hits=set()
  for perm in D4:
   m={u:mat(perm,u) for u in self.S}
   for shift in set(v-h for v in other.S for h in m.values()):
    K=tuple((u,v+shift) for u,v in m.items() if v+shift in other.S)
    if self is other and (all(x==y for x,y in K) or sorted(K)>sorted((y,x) for x,y in K)):continue
    H=frozenset(K)
    if any(H<=F for F in hits):continue
    hits={F for F in hits if not F<H}
    hits.add(H)
  for H in hits:
   yield zip(*sorted(H))
def rect(n=2,m=2):
 return {u*a+v*b for u,v in it.product(range(n),range(m))}
def sheet(direction,O):
 z,y,t=Tr[direction]
 return O|{x+y for x in O}|{x+t for x in O}
def solve(L,mode=1,dump=0):
 R=[];n=0
 for H in L:
  M=Shape(H,n);R.append(M);n+=len(M.v)
 labels=[];eq=[];ub=[]
 def add(total,A,B,sign=1):
  i=np.arange(len(A));idx=A!=0
  total.append((np.zeros(np.count_nonzero(idx),int),B[idx],A[idx]))
 row=0
 for U in R:
  eq.append((np.full_like(U.v,row),U.c,np.ones_like(U.v)));row+=1
 for U,V in it.combinations_with_replacement(R,2):
  for l,h in U.cap(V):
   eq.append((row+U.project(l),U.c,np.ones_like(U.v)))
   eq.append((row+V.project(h),V.c,-np.ones_like(V.v)))
   row+=1<<len(l)
 if mode>=9:
  # Transport all forced zeros to a copy of the original pattern
  seen=[]
  Csave=C.copy() if False else None
  for U in R:
   for j in edges:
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
    width=1<<len(P)
    M=np.array([c for c in it.product(range(3),repeat=len(P))])
    SS=(M==1)@(1<<np.arange(len(P)))
    TT=(M==2)@(1<<np.arange(len(P)))
    E=np.arange(n,n+len(M));n+=len(E)
    eq.append((row+SS,E,np.ones_like(E)))
    eq.append((row+TT+width,E,np.ones_like(E)))
    eq.append((row+src,U.c,-np.ones_like(U.v)))
    eq.append((row+dst+width,U.c,-np.ones_like(U.v)))
    row+=2*width
 elif mode:
  #  for every pair or larger intersection M_B
  for U in R:
   for j in edges:
    if j<0:continue
    P=[u for u in U.V if u+j in U.S]
    for k in range(2,min(len(P),mode)+1):
     for B in it.combinations(P,k):
      vec=U.all(set(B)|{u+j for u in B})-U.none(B)
      if vec.max()<=0:continue
      add(ub,vec,U.c)
      labels.append((fmt(j),tuple(map(fmt,B))))
 def combine(M,r):
  A=ss.coo_matrix(tuple(),shape=(1,1)) if False else None
  x,y,z=[np.concatenate(a) for a in zip(*M)]
  A=ss.coo_matrix((z,(x,y)),shape=(r,n)).tocsr()
  A.eliminate_zeros();return A
 E=combine(eq,row)
 if ub:
  H=combine([(x+i,y,z) for i,(x,y,z) in enumerate(ub)],len(ub))
 else:H=None
 C=np.zeros(n)
 C[R[0].c]=-R[0].all([0])
 rhs=np.zeros(row);rhs[:len(R)]=1
 print('lp',n,row,len(ub),E.nnz,flush=True)
 t0=time.time()
 z=linprog(C,H,None if not ub else np.zeros(len(ub)),E,rhs,method='highs')
 print(z.message,'time',time.time()-t0,flush=True)
 if z.success:
  print(-z.fun,Fraction(-z.fun).limit_denominator(),flush=True)
  for U in R:
   pp=z.x[U.c]
   for w in sorted({abs(u-v) for u,v in each_edge(U.S)}):
    x=next(u for u in U.S if u+w in U.S)
    print(fmt(w),'H', Fraction(np.dot(pp,U.none([x,x+w]))).limit_denominator(),end=' ')
   print()
   if dump>=1:
    for p,v in zip(pp,U.v):
     if p>1e-7:print(Fraction(p).limit_denominator(),''.join(str((v>>j)&1) for j in range(len(U.V))))
  if dump>=2:
   for l,p in zip(labels,z.ineqlin.marginals):
    if abs(p)>1e-7: print(l,Fraction(p).limit_denominator())
 return z
if __name__=='__main__':
 m,n,h,diag,mode,dump=map(int,sys.argv[1:7])
 S=rect(2,2)
 L=[rect(m,n)]
 if h:L+=[sheet(0,S)]
 if diag:L+=[sheet(2,S)]
 solve(L,mode,dump)
