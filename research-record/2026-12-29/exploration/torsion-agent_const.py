import runpy
globals().update({k:v for k,v in runpy.run_path("exploration/torsion-agent_scalar.py").items() if k not in ["__name__","__file__"]})
def constant(M):
 from math import lcm,gcd
 T=sorted([(x*k,y*k,z*k) for x,y,z in triples(M,None) for k in range(1,1+M//y,2)],key=lambda t:t[1])
 rows={}
 g=0
 def add(x,y,s):
  for u,w in y.items():
   a=x.get(u,0)+s*w
   if a: x[u]=a
   elif u in x:del x[u]
 for t in T:
  x,y,z=t
  row={x:Q(1),y:Q(1),z:Q(-2)};coef={t:Q(1)}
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
if __name__=='__main__': constant(10000)
