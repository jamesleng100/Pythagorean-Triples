import numpy as np, scipy.sparse as ss
from scipy.optimize import linprog
import itertools as it, sys, time, math, collections
from fractions import Fraction
O=40
A,B,C,D,E,F=[O**i for i in range(6)]
def fmt(n):
 if n==0:return '0'
 r=[]
 for ch in 'ABCDEF':
  a=(n+O//2)%O-O//2
  if a:r.append(('+' if a==1 else '-' if a==-1 else '%+d'%a)+ch)
  n=(n-a)//O
 return ''.join(r).lstrip('+')
T=[(0,A,B),(C,2*A,D),(C,2*B,E),(D,B+E,F)]
dirs={abs(a-b) for t in T for a,b in it.combinations(t,2)}
pers={abs(sum(t)-3*a) for t in T for a in t}
core=dirs|pers
def pool(R,allp=0):
 p={0}
 for _ in range(R):
  p|={abs(u+a) for u in p for d in (core if allp else dirs) for a in [d,-d]}
 return p
def lp(P,triangle=1,faces=0,dump=0):
 n=len(P);idx={p:i for i,p in enumerate(sorted(P))}
 ub=[];labels=[];x=[];y=[];v=[]
 def add(a,b,pairs,label):
  k=len(ub);ub.append(b);labels.append(label)
  if a:x.append(k);y.append(0);v.append(a)
  for co,w in pairs:
   if w:x.append(k);y.append(idx[abs(w)]);v.append(co)
 for p in P:
  if p:add(-1,0,[(1,p)], (0,p))
 for i,t in enumerate(T):
  for a in t:
   if abs(sum(t)-3*a) in P:add(-3,-1,[(1,sum(t)-3*a)], (1,i,a))
  for s in {a+r for a in t for p in P for r in [p,-p]}:
   if all(abs(s-a) in P for a in t):
    add(-2,0,[(1,s-a) for a in t],(2,i,s))
    add(-1,-1,[(-1,s-a) for a in t],(3,i,s))
 if triangle:
  for a in core if triangle==1 else P:
   if a==0 or a not in P:continue
   for b in P:
    if b==0:continue
    for c in [a+b,abs(a-b)]:
     if c in P and c:
      for e,d,f in ((a,b,c),(b,c,a),(c,a,b)):
       add(0,0,[(1,f),(-1,e),(-1,d)],(4,e,d,f))
      if faces:add(0,1,[(1,a),(1,b),(1,c)],(5,a,b,c))
 mat=ss.coo_matrix((v,(x,y)),shape=(len(ub),n)).tocsr()
 print('start',n,len(ub),mat.nnz,flush=True)
 obj=np.zeros(n);obj[0]=0
 for p in {abs(a-b) for t in T[:3] for a,b in it.combinations(t,2)}:obj[idx[p]]=-1
 res=linprog(obj,mat,ub,bounds=[(4/11,4/11)]+[(0,1)]*(n-1),method='highs')
 print('result',res.fun,Fraction(res.fun).limit_denominator(),res.message,flush=True)
 cnt=0
 for i,dv in enumerate(res.ineqlin.marginals):
  if abs(dv)>1e-7:
   label=labels[i];cnt+=1
   if dump:
    print(Fraction(-dv).limit_denominator(),label[0], *(fmt(u) if j!=1 or label[0] not in (1,2,3) else 'T'+str(u) for j,u in enumerate(label) if j))
 print('witness',cnt,flush=True)
 for p in sorted(core):
  if p in P:print(fmt(p), Fraction(res.x[idx[p]]).limit_denominator())
 return res
if __name__=='__main__':
 R=int(sys.argv[1]); allp=int(sys.argv[2])
 run=lp(pool(R,allp),*map(int,sys.argv[3:]))

