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
 assert min(scores[0].values())>=0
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
 mn=Counter()
 for pat in product((0,1),repeat=15):
  block=[pat[5*j:5*j+5] for j in range(3)]
  score=sum(scores[0][tuple(b for row in block for b in row[j:j+3])] for j in range(3))
  k=sum(block[1])
  mn[k]=min(score,mn.get(k,score))
  if k!=3:assert score>=8*624
 print('window minima by visits',dict(mn)); return scores
verify('checks/square_fifths.txt',(306320,65,11,1681480,1448160),1448160)
scores=verify('checks/square_fifths_stability.txt',(111072,60,11,781308,598704),598704,True)
from itertools import combinations
pairs=list(combinations(range(5),2))
row5=[tuple(int(i not in p) for i in range(5)) for p in pairs]
def block(a,b,c,j):return tuple(row[(j+i)%5] for row in (a,b,c) for i in range(3))
valid={(i,j,k):sum(scores[0][block(row5[i],row5[j],row5[k],m)] for m in range(5)) for i,j,k in product(range(10),repeat=3)}
print('zero 3row configurations',[(pairs[i],pairs[j],pairs[k]) for (i,j,k),s in valid.items() if not s and pairs[i] in [(0,1),(0,2)]])
counts=Counter()
good=[]
cost=[]
for t in product(range(10),repeat=5):
 rows=[row5[i] for i in t]
 if any(sum(col)!=3 for col in zip(*rows)):continue
 cost=sum(valid[t[i],t[(i+1)%5],t[(i+2)%5]] for i in range(5))
 counts[cost]+=1
 if not cost:good.append(tuple(pairs[i] for i in t))
print('counts first 20',sorted(counts.items())[:20])
print('good',len(good))
for g in good:
 if g[0] in [(0,1),(0,2)]:print(g)
def getcost(row):
 return sum(scores[0][tuple(b for k in row for b in k[i:i+3])] for i in range(3))
count=Counter();costbad=10**10;mismatch=Counter()
for bits in product((0,1),repeat=15):
 rows=[bits[5*i:5*i+5] for i in range(3)]
 cost=getcost(rows)
 ok=tuple(tuple(i for i in range(5) if not bit[i]) for bit in rows) in [o[:3] for o in good]
 ok2=sum(rows[1])==3 and sum(rows[2])==3 and any(tuple(i for i in range(5) if not row5[(row5.index(rows[1]))][(i+s)%5])==tuple(i for i in range(5) if not rows[2][i]) for s in (2,3))
 if not ok:costbad=min(costbad,cost)
 if not cost:count[ok,ok2]+=1
 if not ok2:mismatch[cost]+=1
print('zero 3x5 assignments',count,'bad cost min',costbad,'bad pair cost min',min(mismatch))
