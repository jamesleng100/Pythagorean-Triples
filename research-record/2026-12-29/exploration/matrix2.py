import ideal
ideal.P=0
from ideal import *
import pickle,time
def decode(f):
 return {(v&63,(v>>6)&63,(v>>12)&63):t for v,t in f.items()}
def pol(U):
 return {sum(i*ppower(j) for j,i in enumerate(m)):t for m,t in U.items() if t}
def setup():
 b=pickle.load(open('Bs.pkl','rb'))[8]
 F=initial()
 return [pol({(j,i,0):int(a) for (i,j),a in b.terms()}),F[0]],F[1:]
def testpolys():
 x,y,z=(Poly({ppower(j):1}) for j in range(3))
 w=z*(y+x*x)-x**3*y
 v=z*(y*z+x**3)-x*x*y*w
 uy=(z*(z+x*x*y)-x**3*w)
 tw=(v*(z+x*x*y)-x**3*y*z)
 c=y+x**2
 U=Poly({0:1})
 return [(c-z)*(c-z-z),x*z-Poly({0:7})*z+Poly({0:3})*c,y*z-Poly({0:17})*z+Poly({0:8})*c,z*z-Poly({0:49})*z+Poly({0:24})*c],[y,z,v,x,w,uy,tw]
def addrow(r,s,a):
 if a==0:return r
 return {k:t for k in r.keys()|s.keys() if (t:=r.get(k,0)+a*s.get(k,0))}
def comb(r,s,a,b):
 return {k:t for k in r.keys()|s.keys() if (t:=a*r.get(k,0)+b*s.get(k,0))}
def bezout(a,b):
 x,y,z,w=1,0,0,1
 while b:
  q=a//b
  a,b=b,a-b*q
  x,y,z,w=z,w,x-z*q,y-w*q
 return a,x,y
def clean(r,B):
 for i in sorted(B,reverse=True):
  if i in r:
   a=B[i][i]; n=(r[i]+a//2)//a
   if n:r=addrow(r,B[i],-n)
 return r
def spanning(rows):
 B={}
 for i,r in enumerate(rows):
  while r:
   m=max(r);a=r[m]
   if m not in B:
    if a<0:r={k:-t for k,t in r.items()}
    B[m]=clean(r,B)
    break
   s=B[m];b=s[m]
   if a%b==0:r=addrow(r,s,-(a//b))
   else:
    d,u,v=bezout(a,b)
    B[m]=clean(comb(r,s,u,v),{k:b for k,b in B.items() if k<m})
    r=comb(r,s,-b//d,a//d)
 return B
def check(B,r):
 while r:
  m=max(r)
  if m not in B or r[m]%B[m][m]:return False
  r=addrow(r,B[m],-(r[m]//B[m][m]))
 return True
def mat(U,f,F,verbose=True):
 u,v=f
 d=len(U)-1
 assert U[d]==1
 assert v[ppower(2,2)]==-1 and u[ppower(1,7)]==1
 U={ppower(0,i):a for i,a in enumerate(U) if a}
 def rk(m):
  return m&(2**100-1)
 mon=sorted([ppower(2,k)+ppower(1,j)+ppower(0,i) for k in range(2) for j in range(7) for i in range(d)],key=rk)
 idx={x:i for i,x in enumerate(mon)}
 l=len(mon)
 from functools import lru_cache
 @lru_cache(maxsize=None)
 def redm(m):
  if m in idx:return {idx[m]:1}
  if rk(m)>=2<<12:s=v;lead=ppower(2,2);q=1
  elif (rk(m)&4095)>=7<<6:s=u;lead=ppower(1,7);q=-1
  else:s=U;lead=ppower(0,d);q=-1
  return red({k+m-lead:q*a for k,a in s.items() if k!=lead})
 def red(r):
  a={}
  for t,x1 in r.items():
   for k,b in redm(t).items():
    a[k]=a.get(k,0)+x1*b
  return {k:t for k,t in a.items() if t}
 def mred(r,s):
  return red(mul({mon[i]:a for i,a in r.items()},s))
 def info(B):
  return (l,len(B),str(math.prod(s[i] for i,s in B.items()))[:80],max(abs(x).bit_length() for r in B.values() for x in r.values()))
 rows=[red(move(r,a)) for a in mon for r in F]
 rows.sort(key=lambda r:(len(r),max(map(abs,r.values()),default=0)))
 B=spanning(rows)
 if verbose:print('basis',info(B))
 tests,unit=testpolys()
 tests=list(map(red,tests))
 for i in range(5):
  if verbose:print('check',i,[check(B,t) for t in tests])
  if all(check(B,t) for t in tests):return i
  for uu in unit:
   tests=[mred(t,uu) for t in tests]
 return -1
if __name__=='__main__':
 f,F=setup()
 for J in [[-1,1],[-4,1],[1,1],[1,-1,1],[1,-1,1,-1,1]]:
  print(J,mat(J,f,F),flush=True)
