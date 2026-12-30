from fractions import Fraction as F
from math import comb

def polymul(A,B):
 C=[F(0) for _ in range(len(A)+len(B)-1)]
 for i,a in enumerate(A):
  for j,b in enumerate(B): C[i+j]+=a*b
 return C
def polyadd(A,B): return [(A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0) for i in range(max(len(A),len(B)))]
def polyscale(A,v):return [v*a for a in A]
def square(A):return polymul(A,A)
r=F(3,20);t=[F(0),F(1)];u=[1,r]
V=polyadd(polyadd(u,polyscale(square(u),r)),polyscale(square(t),-F(1,2)))
W=polyadd(polyadd(polymul(V,u),polyscale(square(V),r)),polyscale(square(square(u)),-F(1,2)))
P=polyscale(polyadd(polyadd(polymul(square(polymul(V,u)),polyadd(polyadd(square(t),square(u)),[-F(500,297)**2])),square(square(V))),square(W)),4)
print(P)
for a,b in [(0,F(3,4)),(F(3,4),F(5,4))]:
 L=[sum(P[i]*sum(a**(i-k)*b**k*comb(i,k)*comb(8-i,j-k) for k in range(0,min(i,j)+1)) for i in range(9)) for j in range(9)]
 print(a,b,min(L),[round(float(u),4) for u in L])
 assert min(L)>0
