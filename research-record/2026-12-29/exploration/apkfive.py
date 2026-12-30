from APsearch import *
from itertools import combinations
import sys
N=int(sys.argv[1])
A=defaultdict(set)
for x,y,z in triples(N):
 for i,j in combinations([x,y,z],2):
  for t in range(1,N//max(i,j)+1): A[t*i].add(t*j);A[t*j].add(t*i)
print(N,len(A),sum(map(len,A.values())),flush=True)
for i in sorted(A):
 for j in A[i]:
  if j<=i:continue
  for k in A[i]&A[j]:
   if k<=j:continue
   for l in A[i]&A[j]&A[k]:
    if l>k:
     print("K4",i,j,k,l,flush=True)
     for m in A[i]&A[j]&A[k]&A[l]:
      if m>l: print("K5",i,j,k,l,m,flush=True);exit()
print("no K5")
