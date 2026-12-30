from math import gcd
def largest(n):
 t=list(range(n+1))
 for i in range(2,n+1):
  if t[i]==i:
   for j in range(2*i,n+1,i):t[j]=i
 return t
def edges(kmax=41,N=500):
 pf=largest(2*N*N)
 for m in range(2,N+1):
  if pf[m]>kmax:continue
  for n in range(m%2+1,m,2):
   if max(pf[n],pf[m+n],pf[m-n])>kmax or gcd(n,m)>1:continue
   c=m*m+n*n
   if pf[c]<=kmax:
    yield max(pf[m],pf[n],pf[m+n],pf[m-n],pf[c]),m*m-n*n,2*m*n,c
if __name__=='__main__':
 import sympy as S
 t=list(edges(101,800))
 for p in S.primerange(2,102):
  print(p,S.primepi(p),sum(1 for q,*_ in t if q<=p),[e for q,*e in t if p==q] if p<=41 else '')
