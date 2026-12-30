from math import gcd,isqrt
from collections import defaultdict,Counter
def primes(n):
 a=[1]*(n+1)
 for p in range(2,n+1):
  if a[p]:
   yield p
   for j in range(p*p,n+1,p):a[j]=0
def smooth(n,pp):
 for p in pp:
  while n%p==0:n//=p
  if n==1:return True
 return False
def triples(N,L=None):
 pp=list(primes(L)) if L else None
 for m in range(2,isqrt(N)+1):
  for n in range(1,min(m,isqrt(N-m*m)+1)):
   if (m+n)%2==0 or gcd(m,n)>1: continue
   x,y,z=abs(m*m-2*m*n-n*n),m*m+2*m*n-n*n,m*m+n*n
   if pp and not all(smooth(v,pp) for v in (x,y,z)):continue
   yield (x,y,z)
def Qpair(a,b):
 d=gcd(a,b)
 return (a//d,b//d)
def relations(E):
 A={}
 B={}
 for j,t in enumerate(E):
  x,y,z=t
  for i,s in enumerate(t):
   A[(x*y*z//s,s*s)]=(j,i,1)
   A[(s*s,x*y*z//s)]=(j,i,-1)
   for l,w in enumerate(t):
    if i!=l:B[(s,w)]=(j,i,l)
 R=defaultdict(list)
 for a,b in A:
  if a<b:continue
  for c,d in A:
   R[Qpair(a*c,b*d)].append((A[(a,b)],A[(c,d)]))
 S=set()
 for a,b in A:
  for c,d in B:
   r=Qpair(c*b,a*d)
   if r not in R:continue
   for i,j in R[r]:
    k=A[(a,b)];l=B[(c,d)]
    flip=1 if l[1]<l[2] else -1
    S.add((tuple(sorted((a,b,flip*s) for a,b,s in [i,j,k])),(l[0],min(l[1:]),max(l[1:]))))
 return S
if __name__=='__main__':
 import sys
 E=sorted(triples(int(sys.argv[1]),int(sys.argv[2])),key=lambda t:t[2])
 print(len(E),flush=True)
 S=relations(E)
 print(len(S),len({t[1] for t in S}))
 print(Counter(l[0] for t,l in S).most_common(20))
 for i,(t,l) in enumerate(sorted(S)):
  if i>=30:break
  print(' '.join(str(E[j])+'@'+str(b)+('*' if s<0 else '') for j,b,s in t),' -> ',E[l[0]],l[1:])

