import math,time,sys
def triples(n):
 for j in range(2,int(math.sqrt(n))+1):
  for k in range(j%2+1,j,2):
   if math.gcd(j,k)!=1:continue
   c=j*j+k*k
   if c>n:break
   a=j*j-k*k;b=2*j*k
   for i in range(1,n//c+1):
    yield a*i,b*i,c*i
def relations(n):
 hyp={}
 for a,b,c in triples(n):
  if c in hyp:
   d,e=hyp[c]
   yield {a:1,b:1,d:-1,e:-1}
  else:hyp[c]=a,b
def reduce(r,v,p):
 while v and max(v) in r:
  i=max(v);t=v[i]
  for j,a in r[i].items():
   b=(v.get(j,0)-t*a)%p
   if b:v[j]=b
   elif j in v:del v[j]
 return v
def rank(n,p):
 r={};m=0
 s=time.time()
 for v in relations(n):
  m+=1
  reduce(r,v,p)
  if v:
   x=max(v)
   a=pow(v[x],-1,p)
   r[x]={j:(a*b)%p for j,b in v.items()}
 print(n,p,'rows',m,'rank',len(r),'max row',max(map(len,r.values())),'time',time.time()-s,'free',set(range(1,41))-r.keys(),flush=True)
 if n<=7000:print([reduce(r,{i:1},p) for i in range(3,7)])
 return r
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  rank(n,10007)
