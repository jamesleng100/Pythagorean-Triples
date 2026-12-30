from truncated import *
G,t=commonrows(*setup())
def zipreduce(B,r):
 for m in sorted(B,reverse=True):
  if m in r:
   s=B[m]
   n=(r[m]+s[m]//2)//s[m]
   if n:r=addrow(r,s,-n)
 return r
def echelon(L,lim):
 B={};ts=time.time()
 for i,r in enumerate(L):
  if i%15==0:print('row',i,'rank',len(B),'big',max((abs(t).bit_length() for s in B.values() for t in s.values()),default=0),'time',time.time()-ts)
  while r:
   m=max(r)
   a=r[m]
   if abs(a).bit_length()>lim:
    print('overflow')
    return B
   if m not in B:
    if a<0:r={k:-t for k,t in r.items()}
    B[m]=zipreduce(B,r)
    break
   s=B[m];b=s[m]
   if a%b==0:r=addrow(r,s,-(a//b))
   else:
    d,u,v=bezout(a,b)
    B[m]=zipreduce({k:b for k,b in B.items() if k<m},comb(r,s,u,v))
    r=comb(r,s,-b//d,a//d)
 return B
def test(t):
 L=[move(v,14*i) for v in G for i in range(5)]
 L.sort(key=lambda r:(max(r),len(r)))
 B=echelon(L,100000)
 print([check(B,v) for v in t])
 for j in range(4):print([i for i in range(14) if check(B,move(t[j*4+3],i*14))])
test(t)
