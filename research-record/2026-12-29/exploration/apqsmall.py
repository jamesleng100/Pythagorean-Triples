from APsearch import triples,smooth,primes
from collections import defaultdict,Counter
import sys,math
def project(n):
 e=0
 while n%31==0:
  n=n//31*25
  e+=1
 return n,e
def generate(N,P,K,school=0):
 H=[];T=[]
 pp=[p for p in primes(P) if p%8 in [1,5,7]]
 for x,y,z in triples(K):
  if y>K or not all(smooth(t,pp) for t in (x,y,z)):continue
  I=(x,y,z);R=tuple(project(t) for t in I)
  if school==1:
   m=max(t for t,p in R)
  else:m=max(I)
  for u in range(1,N//m+1):
   if u%31==0 or u%2==0 or u%3==0 or not smooth(u,pp):continue
   h=tuple((u*t,s%5) for t,s in R)
   if h not in H:T.append(tuple(u*t for t in I));H.append(h)
 return H,T
def core(H,T,m=2):
 while True:
  d=Counter(t for row in H for t in set(v for v,s in row))
  bad={t for t in d if d[t]<m}
  if not bad:return H,T
  take=[i for i,row in enumerate(H) if not any(t in bad for t,s in row)]
  H=[H[i] for i in take];T=[T[i] for i in take]
def stat(H,T):
 d=Counter(t for row in H for t,s in row)
 tmax={t:max(s for row in H for v,s in row if v==t) for t in d}
 print('vertices',len(d),'edges',len(H),'highest',max([max(t) for t in T]or[0]),'meta',sum(3+s for s in tmax.values()),'shifts',Counter(tmax.values()),'deg',Counter(d.values()),flush=True)
def save(T,name):
 with open(name,'w') as g:
  for row in sorted(T,key=lambda t:t[1]):print(*row,file=g)
if __name__=='__main__':
 n,p,k,s,m=map(int,sys.argv[1:6])
 H,T=generate(n,p,k,s)
 stat(H,T)
 H,T=core(H,T,m);stat(H,T)
 save(T,'/tmp/pt_cover_triples.txt')
