"""Independent finite check. Truth tables before permutation, primitive integral ratio tuples."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from pathlib import Path
from math import gcd,lcm
rows=[(17,31,25),(439,527,485),(5209,16337,12125),(71,97,85)]
for x,y,z in rows:
 assert (x,y,z)==(x,y,z) and x*x + y*y == 2*z*z and 0<x<z<y
completions={F(y,z): F(x,z) for row in rows for x,y,z in permutations(row)}
assert len(completions)==24
r,s=F(31,25),F(527,485)
rs=[(r,s),(s,r),(r,1/s),(1/s,r),(s,1/r),(1/r,s),(1/s,1/r),(1/r,1/s)]
grids=['abcdefghi','abdefhijklm']
def swap(s,m): return ''.join(m.get(x,x) for x in s)
def cycle(*strings):
 return {x:y for s in strings for x,y in zip(s,s[1:]+s[0])}
TURN=cycle('acig','bfhd')
TRANSPOSE=cycle('bd','cg','fh','kl')
HALF=cycle('ai','bh','df','jm','kl')
def permutes(h):
 a=grids[h]
 out=[]
 for _ in range(4):
  out += [a,swap(a,TRANSPOSE)]
  a = swap(a, HALF if h else TURN)
 return out
sym=[permutes(h) for h in (0,1)]
for group,tab in zip(grids,sym):
 assert all(sorted(v)==list(group) for v in tab)
print('Permutation lists',sym)
def actual(R,S):
 T=completions[R*S]
 v=[1,R,R*R,S,R*S,R*R*S,S*S,R*S*S,(R*S)**2, T,R*T,S*T,R*S*T]
 return dict(zip('abcdefghijklm',map(F,v)))
gridvalues=[actual(R,S) for R,S in rs]
shapes=[ [dict(zip(grids[h],(ar[l] for l in p))) for p in sym[h] for ar in gridvalues] for h in (0,1)]
corners=['aej','bfk','dhl','eim']
for vals in gridvalues:
 for a,b,c in corners:
  assert vals[a]*completions[vals[b]/vals[a]]==vals[c]
def primitive(vs):
 vs=tuple(vs)
 if not vs:return ()
 denom=lcm(*(v.denominator for v in vs))
 ints=[int(denom*v) for v in vs]; k=gcd(*ints)
 return tuple(sorted(v//k for v in ints))
def joint(h,letters):
 return Counter(primitive(a[l] for l in letters if l!='_') for a in shapes[h])
def verify(file,expected,constant,check_windows=False):
 lines=Path(file).read_text().splitlines()
 D=int(lines.pop(0))
 eq=pred=cost=0
 edits=[[],[]]
 for line in lines:
  w,h,A,op,B,C=line.split()
  w=int(w);h=int(h); assert w>0
  if op=='-':
   t=int(B);assert joint(h,A)==joint(t,C)
   edits[h].append((w,A)); edits[t].append((-w,C));eq+=1
  else:
   assert op=='>' and set(A.replace('|',''))==set(B) and len(B)==len(set(B))==len(C)
   for V in shapes[h]:
    x,y=B[0],C[0]
    ratio=V[y]/V[x]
    assert ratio in completions and all(V[j]==V[i]*ratio for i,j in zip(B,C))
   edits[h].append((w,A.split('|'),B,C))
   cost+=w*len(B)
   pred+=1
 print(file,D,eq,pred,cost)
 def score0(h,assignment):
  x=dict(zip(grids[h],assignment)); x['_']=1
  total=D*(3-5*x['a']) if h==0 else 0
  for row in edits[h]:
   if len(row)==2:
    w,A=row
    total+=w*all(x[j] for j in A)
   else:
    w,groups,B,C=row
    def H(t):return any(all(t[k] for k in g) for g in groups)
    total+=w*(H({i:x[i]*x[j] for i,j in zip(B,C)})-H({i:1-x[i] for i in B}))
  return total
 scores=[]
 for h,letters in enumerate(grids):
  unsym={bits:score0(h,bits) for bits in product((0,1),repeat=len(letters))}
  scores.append({})
  for bits in unsym:
   x=dict(zip(letters,bits)); B=sum(unsym[tuple(x[j] for j in p)] for p in sym[h])
   scores[h][bits]=B
 print('B0 min,zero count, max',min(scores[0].values()),sum(x==0 for x in scores[0].values()),max(scores[0].values()))
 if not check_windows:assert min(scores[0].values())>=0
 penalty=0
 badfreq=Counter()
 for bits,score in scores[1].items():
  x=dict(zip(grids[1],bits))
  N=sum(all(x[l] for l in corner) for corner in corners);badfreq[N]+=1
  if N==0:assert score>=0
  else: penalty=max(penalty,-(score//N))
  assert score+constant*N>=0
 print('N frequency',dict(badfreq),'penalty',penalty,'error',F(8*cost+4*penalty,8*D))
 assert (D,eq,pred,cost,penalty)==expected
 if not check_windows:return
 states={p:i for i,p in enumerate(product((0,1),repeat=8))}
 INF=10**12
 G=[[INF]*256 for _ in range(256)]
 edges=[]
 for p in product((0,1),repeat=11):
  u,v,w=p[:3],p[3:8],p[8:]
  a=states[u[:2]+v[:4]+w[:2]]
  b=states[u[1:]+v[1:]+w[1:]]
  score=scores[0][u+v[1:4]+w]
  cost=score-1024*(sum(v)<3)
  G[a][b]=min(G[a][b],cost)
  edges.append((a,b,cost))
 print('Edges and raw minimum',len(edges),min(w for x,y,w in edges))
 for k in range(256):
  g=G[k]
  for i,d in enumerate(G):
   if d[k]==INF:continue
   dk=d[k]
   for j in range(256):
    if g[j]<INF and d[j]>dk+g[j]:d[j]=dk+g[j]
 assert all(0<=G[k][k]<INF for k in range(256))
 phi=G[0]
 assert min(phi[i]-phi[j]+cost for i,j,cost in edges)>=0
 print('cycle cost min',min(G[i][i] for i in range(256)),'potential min,max',min(phi),max(phi))
verify('checks/square_fifths.txt',(306320,65,11,1681480,1448160),1448160)
verify('checks/square_fifths_stability.txt',(18432,62,12,127688,102688),102688,True)
