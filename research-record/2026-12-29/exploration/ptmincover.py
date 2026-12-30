from apshrink import *
import itertools as it
base=[tuple(map(int,l.split())) for l in open('/tmp/pt_223') if all(int(a)%961 for a in l.split())]
fav={tuple(map(int,l.split())) for l in open('checks/square_cover.txt')}
def shrinkone(T, mode,seed):
 out='/tmp/pt_cut_{}_{}'.format(mode,seed)
 T=T[:]
 random.seed(seed)
 H=[tuple(project(a) for a in t) for t in T]
 H,T=core(H,T,2)
 for cycle,width in enumerate([6,3,1,1]):
  def profile(T):return Counter(project(a)[0] for t in T for a in t)
  d=profile(T)
  vertices=list(d)
  if mode&1:
   random.shuffle(vertices)
   vertices.sort(key=lambda a:(d[a]*random.uniform(.5,1.3),-a))
   if mode&2:vertices.sort(key=lambda a:any(t in fav and a in [project(b)[0]for b in t] for t in T))
  else:
   vertices=list(T)
   random.shuffle(vertices)
   vertices.sort(key=lambda t:min(d[project(a)[0]] for a in t)+random.random()*1.2)
   if mode&2:vertices.sort(key=lambda t:t in fav)
  for i in range(0,len(vertices),width):
   X=set(vertices[i:i+width])
   B=[t for t in T if ((not X&{project(a)[0] for a in t}) if mode&1 else t not in X)]
   if len(B)==len(T):continue
   H=[tuple(project(a) for a in t) for t in B]
   _,B=core(H,B,2)
   if not B:continue
   w=run(B,1,50000 if cycle>1 else 24000)
   if w[0]=='UNSAT':
    T=B
    print(out,i,w,flush=True)
    save(T,out)
  print(out,'cycle',cycle,run(T,1,120000),flush=True)
  if cycle==2:mode^=1
if __name__=='__main__':
 for mode,seed in [(3,3),(1,4),(2,9),(0,8)]:
  shrinkone(base,mode,seed)
