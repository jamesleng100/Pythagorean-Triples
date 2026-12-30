import runpy
globals().update({k:v for k,v in runpy.run_path("exploration/torsion-agent_const.py").items() if k not in ["__name__","__file__"]})
from collections import defaultdict,Counter
from itertools import combinations_with_replacement
from random import Random
def find3(H,P):
 rng=Random(101)
 L=defaultdict(lambda:rng.getrandbits(100))
 def log(n):
  return sum(L[p] for p in fr(n))
 T=sorted([t for t in triples(H,None) if not P or max(p for n in t for p in fr(n))<=P],key=lambda t:t[2])
 ds={};e={}
 print("trips",len(T),flush=True)
 for i,t in enumerate(T):
  for j in range(3):
   d=sum(map(log,t))-3*log(t[j]); edge=log(t[(j+1)%3])-log(t[(j+2)%3])
   e[edge]=i*3+j
   for z in [-1,1]:ds[z*d]=(i*3+j)*z if z==1 else -(i*3+j+1)
 D=sorted(ds)
 def pos(i):return i if i>=0 else -i-1
 pairs=defaultdict(list)
 for i,a in enumerate(D):
  for b in D[i:]:
   if not a+b:continue
   pairs[a+b].append((ds[a],ds[b]))
 paths=defaultdict(set)
 for r,e0 in e.items():
  for a in D:
   for b,c in pairs.get(r-a,()):
    paths[e0].add(tuple(sorted(map(pos,(ds[a],b,c)))))
 print("hits",len(paths),sum(map(len,paths.values())),flush=True)
 return T,paths
if __name__=='__main__':
 T,paths=find3(int(sys.argv[1]),int(sys.argv[2]))
 for j,U in list(paths.items())[:20]:
  print(T[j//3],T[j//3][j%3],len(U))
  for u in list(U)[:3]:print([(T[i//3],T[i//3][i%3]) for i in u])
