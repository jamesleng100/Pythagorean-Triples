import runpy
globals().update({k:v for k,v in runpy.run_path("exploration/torsion-agent_const.py").items() if k not in ["__name__","__file__"]})
def diag(M,stop=1,limit=None):
 from math import lcm,gcd
 T=sorted([(x*k,y*k,z*k) for x,y,z in triples(M,None) for k in range(1,1+M//z,2)],key=lambda t:t[2])
 rows={};orig={}
 def add(x,y,s):
  for u,w in y.items():
   a=x.get(u,0)+s*w
   if a: x[u]=a
   elif u in x:del x[u]
 def process(row,coef,insert=True):
  while row:
   j=max(row);w=row[j]
   if j in rows:
    a,b=rows[j]
    add(row,a,-w);add(coef,b,-w)
   else:
    if insert:rows[j]=({u:v/w for u,v in row.items()},{u:v/w for u,v in coef.items()})
    return False
  return True
 best=0
 for t in T:
  x,y,z=t
  if z not in orig:orig[z]=t;continue
  u,v,_=orig[z]
  row={x:Q(1),y:Q(1),u:Q(-1),v:Q(-1)};coef={t:Q(1),orig[z]:Q(-1)}
  process(row,coef)
 for z,t in orig.items():
  if limit and z>limit:break
  x,y,z=t
  row={x:Q(1),y:Q(1),z:Q(-2)};coef={t:Q(1)}
  if process(row,coef,False):
   d=lcm(*(w.denominator for w in coef.values()))
   if gcd(best,d)!=best:
    best=gcd(best,d)
    print("witness",z,best,d,len(coef),flush=True)
    yield t,d,{t:int(v*d) for t,v in coef.items()}
    if best==stop:return
 print("rank",len(rows),len(orig),flush=True)
if __name__=='__main__':
 for h in map(int,sys.argv[1:]):
  print(h,flush=True);list(diag(h))
