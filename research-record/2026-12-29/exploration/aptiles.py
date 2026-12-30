from itertools import combinations,product
def tiles(n,m):
 T={}
 for z in (2,3):
  for B in combinations(range(5),3):
   s=tuple(int((i+z*j)%5 in B) for j in range(m) for i in range(n))
   T.setdefault(s,[]).append((z,B))
 return T
def extend(T,n,m,dir):
 if dir==0:
  mat=[([j*n+i for j in range(m) for i in range(1,n)],[j*n+i for j in range(m) for i in range(n-1)])]
  nn=n+1;mm=m
 else:
  mat=[(list(range(n,n*m)),list(range(n*(m-1))))]
  nn=n;mm=m+1
 W={}
 (ii,jj),=mat
 for S in T:
  for U in T:
   if all(S[i]==U[j] for i,j in zip(ii,jj)):
    A=tuple(S[j*n+i] if j<m and i<n else U[j*n+i-(1 if dir==0 else n)] for j in range(mm) for i in range(nn))
    W[A]=None
 return W,nn,mm
if __name__=='__main__':
 T=tiles(3,3)
 m=n=3
 print(len(T))
 for i in range(32):
  T,n,m=extend(T,n,m,i%2)
  print(n,m,len(T),len(tiles(n,m)),flush=True)
  if i<3:
   for s in set(T)-set(tiles(n,m)):
    print('/'.join(''.join(map(str,s[n*j:n*(j+1)])) for j in range(m)))
  if len(T)>4000:break
