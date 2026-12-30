import math,itertools
from fractions import Fraction as F
from collections import Counter
def trip(S):
  D=set(S)
  return [(a,b,c) for a in S for b in S if a<b and (c:=math.isqrt(a*a+b*b)) in D and a*a+b*b==c*c]
def smooth(P,N):
  D=[]
  for i in range(1,N+1):
    k=i
    for p in P:
      while k%p==0:k//=p
    if k==1:D.append(i)
  return D
def denoms(T):
  # let d=1/c, k=a/b, l=c/b, l/k=c/a
  # B_{1/c} + X = S^{a/bc} B_{1/b} + S^{-b/ac} B_{1/a}
  return math.lcm(*(d for a,b,c in T for d in [F(a,b*c).denominator,F(b,a*c).denominator]))
def prune(T):
  while True:
    deg=Counter(v for t in T for v in t)
    new=[t for t in T if all(deg[x]>1 for x in t)]
    if len(new)==len(T):return T
    T=new
def info(T):
  return len(set(x for t in T for x in t)),len(T),denoms(T)
if __name__=="__main__":
  for p in range(3,10):
    P=[2,3,5,7,11,13,17,19,23][:p]
    for N in [250,500,1000,2500,5000]:
      T=trip(smooth(P,N))
      print(p,N, info(T),info(prune(T)))

