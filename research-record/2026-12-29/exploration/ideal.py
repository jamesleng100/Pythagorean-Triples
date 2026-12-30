from itertools import combinations
from collections import Counter
from functools import reduce
import math
import sys
from smooth import edges
P=10007
def norm(row):
    out={}
    for i,a in row.items():
        if P:a%=P
        if a:out[i]=a
    return out
def scaled_add(r,s,x):
    a=r.copy()
    for i,t in s.items():
        v=a.get(i,0)+x*t
        if P:v%=P
        if v:a[i]=v
        else:a.pop(i,None)
    return a
def scale(r,x):
    return norm({i:a*x for i,a in r.items()})
def mul(r,s):
    a=Counter()
    for i,x in r.items():
        for j,y in s.items():
            a[i+j]+=x*y
    return norm(a)
def move(r,d):return {i+d:a for i,a in r.items()}
def ppower(i,j=1):return j*((1<<100)+(1<<(6*i)))
def vreduce(r):
    n=next(iter(r))
    t=0
    for i in range(16):
        if (n>>(6*i))&63:
            t+=ppower(i,min((k>>(6*i))&63 for k in r))
    if t:return move(r,-t)
    return r
def variables(k):
    return [p for p in range(2,k+1) if all(p%i for i in range(2,p))]
def starter(k):
    V=variables(k)+[0]
    def idx(a):
        t=0
        for i,p in enumerate(V[:-1]):
            while a%p==0:a//=p;t+=ppower(i)
        assert a==1
        return t
    return [{idx(a):1,idx(b):1,idx(c)+ppower(len(V)-1):-1} for _,a,b,c in edges(k,100)]
def term(v,m):
    return ''.join(str(q or 'C')+(('^'+str(t)) if t>1 else '')+' ' for i,q in enumerate(v) if (t:=(m>>(6*i))&63)) or '1'
def show(v,r):
    return ' + '.join(f'{j if not P or j*2<=P else j-P}*{term(v,k)}' for k,j in sorted(r.items(),reverse=True))
def elim(rows,B):
    new=[]
    for r in sorted(rows,key=lambda r:(max(r),len(r))):
        while r:
            t=max(r)
            if t not in B:
                if P:r=scale(r,pow(r[t],-1,P))
                elif r[t]==-1:r=scale(r,-1)
                elif r[t]!=1:break
                B[t]=r
                new.append(r)
                break
            r=scaled_add(r,B[t],-r[t])
            if r:r=vreduce(r)
    return new
def grow(k=17,T=6):
    V=variables(k)+[0]
    B={}
    rows=[norm(r) for r in starter(k)]
    for t in range(T):
        new=elim(rows,B)
        print('epoch',t,len(B),len(new),'linear',len([x for x in B if x>>100==1]),'size',max(len(r) for r in new) if new else '-')
        for r in new:
            if max(r)>>100<=1:print(show(V,r))
        if len(B)>10000 or len(new)==0:break
        rows=[move(r,ppower(i)) for i in range(len(V)) for r in new]
    return B
if __name__=='__main__':
    if len(sys.argv)>1:P=int(sys.argv[1])
    B=grow(17,6)

class Poly(dict):
 def __add__(r,s):
    return Poly(scaled_add(r,s,1))
 def __mul__(r,s):
    return Poly(mul(r,s))
 def __sub__(r,s):
    return Poly(scaled_add(r,s,-1))
 def __pow__(r,m):
    return reduce(lambda x,y:x*y,[r]*m,Poly({0:1}))
def initial():
 x,y,z=(Poly({ppower(j):1}) for j in range(3))
 w=z*(y+x*x)-x**3*y
 v=z*(y*z+x**3)-x*x*y*w
 uy=(z*(z+x*x*y)-x**3*w)
 tw=(v*(z+x*x*y)-x**3*y*z)
 return [vreduce(e) for e in [
   y**2*w+x**4-z*(z+x*x*y),
   y**3*v+x**2*uy-y*z*z*(y+x*x),
   w*uy+x*x*y**3-y*z*(y*z+x**3),
   (y+x*x)*tw-z*w*(y*z+x**3),
   (y*y*w+x*x*z*uy)*w-y*(z+x*x*y)*tw, (y+x*x)*v-z*(z+x*x*y) ]]
def smallgrow(T=20):
    V=[2,3,5]
    B={}
    rows=initial()
    for t in range(T):
        new=elim(rows,B)
        print('epoch',t,len(B),len(new),'linear',len([x for x in B if x>>100==1]),'size',max(len(r) for r in new) if new else '-')
        for r in new:
            if max(r)>>100<=2:print(show(V,r))
        if len(B)>6000 or len(new)==0 or len([x for x in B if x>>100==1])>=2:break
        rows=[move(r,ppower(i)) for i in range(len(V)) for r in new]
    return B
