from pt_momentfast import support
import sys
k,p,q=map(int,sys.argv[1:])
A=open('/tmp/pt_freq_%d_%d_%d'%(k,p,q))
n,m=map(int,next(A).split())
R=[list(map(int,l.split())) for l in A]
assert len(R)==m
cols={}
for x,y,z,a,b,w in R:
 for mask,t in ((a,support(x)^support(z)),(b,support(y)^support(z))):
  for r in t:
   cols[r]=cols.get(r,(1<<n)-1)&mask
  for r in cols.keys()-t:cols[r]&=~mask
for x,y,z,a,b,w in R:
 for mask,t in ((a,support(x)^support(z)),(b,support(y)^support(z))):
  for r in cols.keys()-t:cols[r]&=~mask
assert set(cols.values())=={1<<i for i in range(n)}
print(n,m)
print(*sorted(cols,key=cols.get))
for x,y,z,a,b,w in R:print(x,y,z,w)
print("W",sum(r[-1] for r in R),"max",max(max(r[:3]) for r in R),"num primes",len(cols),file=sys.stderr)

