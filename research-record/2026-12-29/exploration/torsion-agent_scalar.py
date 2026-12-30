import runpy
globals().update({k:v for k,v in runpy.run_path("exploration/torsion-agent-sq.py").items() if k not in ["__name__","__file__"]})
from fractions import Fraction as Q
def fr(n):
 q=2
 while n!=1:
  while n%q==0:
   yield q
   n//=q
  q+=1
def scalar(M,weights=(1,1,-2)):
 from math import lcm,gcd
 T=sorted(triples(M,None),key=lambda t:t[2])
 rows={}
 g=0
 def add(x,y,s):
  for u,w in y.items():
   a=x.get(u,0)+s*w
   if a: x[u]=a
   elif u in x:del x[u]
 for t in T:
  row={};coef={t:Q(1)}
  for n,f in zip(t,weights):
   for p in fr(n):add(row,{p:Q(f)},Q(1))
  while row:
   j=max(row);w=row[j]
   if j in rows:
    a,b=rows[j]
    add(row,a,-w);add(coef,b,-w)
   else:
    rows[j]=({u:v/w for u,v in row.items()},{u:v/w for u,v in coef.items()});break
  if not row:
   d=lcm(*(v.denominator for v in coef.values()))
   z=int(d*sum(coef.values()))
   if gcd(g,z)!=g:
    g=gcd(g,z);print("obstruction",t,g,z,{t:int(v*d) for t,v in coef.items()})
   if g==1:break
 return rows
if __name__=='__main__': scalar(2000)
