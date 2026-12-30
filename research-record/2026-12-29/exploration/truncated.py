from matrix2 import *
def commonrows(f,F):
 u,v=f
 from functools import lru_cache
 @lru_cache(None)
 def redm(m):
  if m[2]>=2:s=v;lead=(0,0,2);q=1
  elif m[1]>=7:s=u;lead=(0,7,0);q=-1
  else:return {m[0]*14+m[1]+m[2]*7:1}
  return red({tuple(a+b-c for a,b,c in zip(k,m,lead)):q*x for k,x in s.items() if k!=lead})
 def red(r):
  a={}
  for t,x1 in r.items():
   for k,b in redm(t).items():
    a[k]=a.get(k,0)+x1*b
  return {k:t for k,t in a.items() if t}
 u,v=decode(u),decode(v)
 rows=[]
 for r in F:
  for i in range(7):
   for j in range(2):
    q=red(decode(move(r,ppower(1,i)+ppower(2,j))))
    if q:rows.append(move(q,-14*(min(q)//14)))
 tests,units=testpolys()
 targets=[]
 for t in tests:
  a=red(decode(t))
  ts=[a]
  for r in units[:3]:
   t=mul(t,r)
   a=red(decode(t))
   ts.append(a)
  targets.extend(ts)
 return rows,targets
def run(n=8,p=10007,info=True):
 f,F=setup()
 rows,t=commonrows(f,F)
 if info:print('rows',len(rows),'max degree',max(max(v)//14 for v in rows),'tests',[max(v)//14 for v in t])
 G=[move(v,14*i) for v in rows for i in range(n)]
 G.sort(key=lambda a:(max(a),len(a)))
 if p:
  ideal.P=p;B={}
  for r in G:
   r=norm(r)
   while r:
    m=max(r)
    if m not in B:
     B[m]=scale(r,pow(r[m],-1,p))
     break
    r=scaled_add(r,B[m],-r[m])
  def test(r):
   while r:
    m=max(r)
    if m not in B:return False
    r=scaled_add(r,B[m],-r[m])
   return True
  ideal.P=0
  def test(r):
   while r:
    m=max(r)
    if m not in B:return False
    b=B[m]
    r={i:s%p for i,s in addrow(r,b,-r[m]).items() if s%p}
   return True
 else:
  B=spanning(G)
  def test(r):return check(B,r)
 if info:print('n',n,'p',p,'B',len(B),max(B),'max len',max(len(r) for r in B.values()),'max bits',max(abs(t).bit_length() for r in B.values() for t in r.values()))
 print(n,p,[next((i for i in range(0,18) if test(move(r,14*i))),None) for r in t])
if __name__=='__main__':
 for n in (3,4,5):
  for p in [10007,2,3,5,7]:
   run(n,p)
