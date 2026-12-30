from math import gcd
from itertools import combinations
allowed=[set([(j+k)%5 for k in [0,1,3]]) for j in range(5)]
def triples(N):
 rows=[]
 for m in range(2,int(N**.5)+1):
  for n in range(1+m%2,m,2):
   if gcd(m,n)!=1:continue
   x,y,z=abs(m*m-n*n-2*m*n),m*m-n*n+2*m*n,m*m+n*n
   assert 0<x<z<y and x*x+y*y==2*z*z
   if y>N:break
   for d in range(1,N//y+1,2):
    if d%3: rows.append(tuple(d*k for k in (x,y,z)))
 return sorted(set(rows),key=lambda t:t[1])
def solve(N):
 rows=triples(N)
 edges={v:[] for row in rows for v in row}
 for row in rows:
  for v in row:edges[v].append(tuple(k for k in row if k!=v))
 perms={k:set.union(*[t-k for t in allowed if k<t]) if any(k<t for t in allowed) else set() for k in [frozenset(),*(frozenset((i,)) for i in range(5)),*(frozenset(p) for p in combinations(range(5),2))]}
 labels={}
 nodes=[0]
 def dfs():
  nodes[0]+=1
  if len(labels)==len(edges):return True
  best=10.0
  for u,T in edges.items():
   if u in labels:continue
   ok=set(range(5))
   for i,j in T:
    if i in labels and j in labels:
     if labels[i]==labels[j]:return False
     ok &= perms[frozenset((labels[i],labels[j]))]
    elif i in labels:ok.discard(labels[i])
    elif j in labels:ok.discard(labels[j])
    if not ok:return False
   if len(ok)-len(T)*.1<best:v,poss,best=u,ok,len(ok)-len(T)*.1
  if len(labels)==0:poss={0}
  if len(labels)==1:poss&={1,2}
  for k in poss:
   labels[v]=k
   if dfs():return True
  del labels[v]
  return False
 sat=dfs()
 print(N,'sat',sat,'nodes',nodes[0],'bases',len(edges),'rows',len(rows),flush=True)
 return sat
if __name__=='__main__':
 for N in [49,97,145,209,251,301,401,501,601,701,801,901,1001]:
  if not solve(N):break
