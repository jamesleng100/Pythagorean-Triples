import numpy as np
import scipy.optimize as so
from pt_momentfast import *
import os,sys
def generate(E):
 pl=sorted({p for e in E for x in e for p in support(x)})
 r={p:1<<i for i,p in enumerate(pl)}
 v=[[sum(r[p] for p in support(x)) for x in e] for e in E]
 return pl,[(a^c,b^c) for a,b,c in v]
def basis(V):
 table={}
 def go(x):
  code=0
  while x:
   r=x.bit_length()
   if r not in table:
    code^=1<<len(table)
    table[r]=(x,1<<len(table))
    return code
   t,j=table[r];code^=j;x^=t
  return code
 W=[(go(u),go(v)) for u,v in V]
 return W,len(table)
def dyn(E,V,k,shift=0):
 # subset leading rank
 c=0;t=[]
 for i,(u,v) in enumerate(V):
  if max(u,v)<1<<k:t.append(i)
 return t
def greedy(E,V,k,study=False):
 basis=[0]*(max(max(x) for x in V).bit_length()+1)
 def project(w,basis):
  for i in range(w.bit_length(),0,-1):
   if (w>>(i-1))&1:w^=basis[i]
  return w
 def add(w):
  p=project(w,basis);j=p.bit_length()
  if j==0:return
  basis[j]=p
  for i,b in enumerate(basis):
   if i!=j and b>>(j-1)&1:basis[i]^=p
 edges=[]
 for l in range(k):
  locs=Counter(); counts=Counter()
  for u,v in V:
   a,b=project(u,basis),project(v,basis)
   if a==b==0:continue
   for z in {a,b,a^b}-{0}:
    counts[z]+=1
    if min(a,b)==0 or a==b:locs[z]+=1
  x=max(counts,key=lambda z:locs[z]*11+counts[z]**.65)
  add(x)
  if study:print(l+1,x,counts[x],locs[x])
 return [i for i,(u,v) in enumerate(V) if not(project(u,basis)|project(v,basis))]
if __name__=='__main__':
 E=all_list('/tmp/pt_momentX')[:8000]
 E=E[:int(sys.argv[2])] if len(sys.argv)>2 else E
 pl,V=generate(E)
 W,n=basis(V)
 k=int(sys.argv[1])
 sel=dyn(E,W,k)
 print(n,pl[:25],len(sel),len(E),flush=True)
 if len(sys.argv)>=4:sel=greedy(E,V,k,True)
 print('result',len(sel))
 E=[E[j] for j in sel];V=[V[j] for j in sel]
 W,n=basis(V)
 with open('/tmp/pt_slp'+str(k),'w') as f:
  print(n,len(W),file=f)
  for e,(a,b) in zip(E,W):print(*e,a,b,file=f)
 print(n,len(W),len({v for e in E for x in e for v in support(x)}))

