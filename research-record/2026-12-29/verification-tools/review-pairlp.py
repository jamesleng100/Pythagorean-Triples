from itertools import *
from fractions import Fraction
from random import Random
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np,sys
T=[(1,7,5),(31,49,41),(17,31,25),(41,113,85)]
rng=Random(4123); U={1:0};qv={0:Fraction(1)}
def l(n):
 if n in U: return U[n]
 i=next((i for i in range(2,n) if n%i==0),0)
 v=l(i)+l(n//i) if i else rng.getrandbits(90)
 U[n]=v;qv[v]=Fraction(n);qv[-v]=Fraction(1,n);return v
L=[[l(n) for n in t] for t in T]
S=set()
def add(*a):
 v=sum(a)
 if v in qv: return v
 w=Fraction(1)
 for f in a:w*=qv[f]
 qv[v]=w;qv[-v]=1/w;return v
for t in L:
 for i,j in permutations(t,2):S.add(add(i,-j))
W={0}
for k in range(int(sys.argv[1])): W|={add(w,s) for w in W for s in S}
# add shortened paths
A=[]
for t in L:
 for i,j,k in permutations(t,3):
  z=add(i,j,-k,-k)
  A.append(z)
  W.update([z,-z])
if len(sys.argv)>=3:
 W|={add(w,a) for a in A for w in A}|{add(w,-a) for a in A for w in A}|{add(-w,-a) for a in A for w in A}
D={n:i+1 for i,n in enumerate(sorted(set(map(abs,W))))}
print(len(W),len(D),flush=True)
I=[];J=[];X=[];R=[];names=[]
def row(co,v,*u,n=''):
 names.append((n,v,[(f,qv[abs(s)]) for f,s in u],co));I.append(len(R));J.append(0);X.append(co)
 for f,s in u:I.append(len(R));J.append(D[abs(s)]);X.append(f)
 R.append(v)
for t in L:
 for i,j,k in permutations(t,3):
  row(2,1,(-1,i-j),n='ed')
  row(3,2,(1,i+j-2*k),n='short')
 for w in W:
  z=[w+y-t[0] for y in t]
  if all(u in W for u in z):
   row(1,0,*[(-1,u) for u in z],n='tri≥a')
   row(2,2,*[(1,u) for u in z],n='tri≤2m')
for u,v in combinations_with_replacement(D.keys(),2):
 if not u:continue
 for w in [abs(u-v),u+v]:
  if w not in D or w<v:continue
  for z in [(-1,-1,1),(1,-1,-1),(-1,1,-1),(1,1,1)]:
   row(0,int(sum(z)>0),*zip(z,[u,v,w]),n='d')
for u in D:row(1,1,(1,u),n='dmax')
print(len(R),flush=True)
X=coo_matrix((X,(I,J)),shape=(len(R),len(D)+1)).tocsr()
c=np.zeros(len(D)+1);c[0]=-1;bd=np.zeros((len(D)+1,2));bd[:,1]=1;bd[1,1]=0
res=linprog(c,A_ub=X,b_ub=R,bounds=bd,options={'time_limit':180})
print(res.message,res.fun,Fraction(res.fun).limit_denominator(1000) if res.fun else '?',flush=True)
if res.success:
 for n,a in zip(names,res.ineqlin.marginals):
  if a<-1e-7:print(round(a,6),n)
 for t in L:
  print('tr:',[qv[s] for s in t], [round(res.x[D[abs(u-v)]],6) for u,v in combinations(t,2)])
