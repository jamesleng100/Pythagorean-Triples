from math import gcd,isqrt
import sys
def triples(M,pr):
 for m in range(2,isqrt(M)+1):
  for n in range(1,min(m,1+isqrt(M-m*m))):
   if (m+n)%2==0 or gcd(m,n)>1:continue
   x,y,z=m*m+2*m*n-n*n,abs(m*m-2*m*n-n*n),m*m+n*n
   if z>M: continue
   if pr and not all(smooth(w,pr) for w in (x,y,z)):continue
   yield y,x,z
def smooth(x,pr):
 for p in pr:
  while x%p==0:x//=p
 return x==1
def sieve(M):
 a=list(range(M+1))
 for p in range(2,isqrt(M)+1):
  if a[p]!=p:continue
  for j in range(p*p,M+1,p):a[j]=p
 return a
def words(T):
 s=sieve(max(max(t) for t in T))
 names={}
 def word(x):
  w=0
  while x>1:
   p=s[x]; x//=p
   i=names.setdefault(p,len(names));w^=1<<i
  return w
 pairs=[]
 for x,y,z in T:
  a,b,c=map(word,(x,y,z));pairs.append((a^c,b^c))
 return names,pairs
def solve(T):
 names,pairs=words(T)
 sortedT=sorted(zip(pairs,T),key=lambda t:max(t[0]))
 print(len(names),len(T))
 labels={}
 def visit(i,v):
  nonlocal labels
  if i==len(names):return v
  for w in (v,v|(1<<i)):
   bad=False
   for (a,b),t in sortedT:
    j=max(a,b).bit_length()-1
    if i<j:break
    if not (((a&w).bit_count()|(b&w).bit_count())&1):bad=True;break
   if bad: continue
   ok=visit(i+1,w)
   if ok!=None:return ok
  return None
 ok=visit(0,0)
 if ok!=None: print('solved', [p for p,i in names.items() if ok&(1<<i)])
 else: print('UNSAT')
if __name__=='__main__':
 M=int(sys.argv[1]); L=int(sys.argv[2]);pr=[j for j,a in enumerate(sieve(L)) if j==a and j%8 in (1,5,7) and j>1]
 T=sorted(triples(M,pr),key=lambda t:t[2])
 if len(T)<50:print(T)
 solve(T)
def rainbow3(T):
 names,pairs=words(T)
 s=sieve(max(max(t) for t in T))
 def word(x):
  w=[0]*len(names)
  while x>1:
   p=s[x]; x//=p
   w[names[p]]+=1
  return w
 relations={};single=[]
 for x,y,z in T:
  a,b,c=map(word,(x,y,z))
  row=[(i+j+k)%3 for i,j,k in zip(a,b,c)]
  current={(x,y,z):1}
  for i in range(len(row)):
   if not row[i]:continue
   if i in relations:
    m=row[i];coef,old=relations[i]
    row=[(j-k*m)%3 for j,k in zip(row,coef)]
    for t,z0 in old.items():current[t]=(current.get(t,0)-m*z0)%3
   else:
    m=row[i];relations[i]=([j*m%3 for j in row],{t:z0*m%3 for t,z0 in current.items() if z0});break
  single.append(((x,y,z),[(i-j)%3 for i,j in zip(a,c)]))
 for t,row in single:
  current={}
  for i in range(len(row)):
   if row[i] and i in relations:
    m=row[i];coef,old=relations[i]
    row=[(j-k*m)%3 for j,k in zip(row,coef)]
    for t0,z0 in old.items():current[t0]=(current.get(t0,0)+m*z0)%3
  if not any(row):return t,{u:v for u,v in current.items() if v}
def paths(T):
 from fractions import Fraction as F
 flips={};edge={}
 for t in T:
  x,y,z=t
  for a in t:
   d=F(x*y*z,a**3)
   for w in (d,1/d):flips[w]=(t,a)
   for b in t:
    if a!=b:edge[F(a,b)]=(t,a,b)
 for a in flips.keys()&edge.keys():
  print('single',a,flips[a],edge[a]);return
 for a in flips:
  for b in flips:
   if a*b in edge:
    print('two',a,flips[a],b,flips[b],edge[a*b]);return
def mincore(T):
 def sat(T):
  if not T:return True
  names,words0=words(T)
  def branch(rows):
   if not rows:return True
   if (0,0) in rows:return False
   a,b=min(rows,key=lambda p:((p[1]==0)+(p[0]==0)+(p[1]==p[0])==0,max(*p)))
   for w in {a,b}:
    if w==0:continue
    if w==1:return branch(rows-{(a,b)})
    bit=(1<<(w.bit_length()-1));u=w^1
    proj=lambda z:z^u if z&bit else z
    R={(proj(x),proj(y)) for x,y in rows}
    R={(x,y) for x,y in R if x!=1 and y!=1}
    if branch(R):return True
   return False
  return branch({(x*2,y*2) for x,y in words0})
 if sat(T): return None
 U=T[:]
 for t in T[::-1]:
  V=[s for s in U if t!=s]
  if not sat(V):U=V
 return U
