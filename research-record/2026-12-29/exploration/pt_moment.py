from itertools import combinations,product
from collections import defaultdict, Counter
from ap_spectrum import factor
from functools import reduce
def setxor(S):
 ans=set()
 for s in S:
  ans.symmetric_difference_update(s)
 return ans
from functools import lru_cache
@lru_cache(maxsize=200000)
def support(x):
 return frozenset(p for p,n in factor(x).items() if n%2)
def P(u,v):
 ans={frozenset()}
 for l in [u,v]:
  ans=setxor([ans,[frozenset([p]) for p in l]])
 for p in u:
  for q in v:
   ans.symmetric_difference_update([frozenset([p,q])])
 return ans
def solve(edges,fun):
 table={}
 for i,e in enumerate(edges):
  x,y,z=e
  a,b,c=map(support,e)
  u,v=a^c,b^c
  row=fun(u,v)
  index={i}
  while len(row)>1 or row and frozenset() not in row:
   n=max(row,key=lambda s:sorted(s,reverse=True))
   if n in table:
    r,j=table[n]
    row.symmetric_difference_update(r)
    index.symmetric_difference_update(j)
   else:
    table[n]=(row,index)
    break
  if row=={frozenset()}:
   print("solved",i,len(index),max(e))
   return [edges[k] for k in sorted(index)]
 print("not solved", len(table),len(edges))
def all_list(path="/tmp/APsorted"):
 return [tuple(map(int,l.split()[1:])) for l in open(path)]
if __name__=='__main__':
 E=all_list()
 print(solve(E,P))
 s=[e for e in E if 1 in [len(support(e[i])^support(e[j])) for i,j in combinations(range(3),2)]]
 h=[e for e in E if any(support(e[i])==support(e[j]) for i,j in combinations(range(3),2))]
 print(len(s),len(h),h[:50])

