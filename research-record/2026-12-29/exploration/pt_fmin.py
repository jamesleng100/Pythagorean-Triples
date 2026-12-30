from pt_signopt import *
import subprocess
def setup(k,m=980,g=True):
 E=all_list('/tmp/pt_momentX')[:m]
 pl,V=generate(E)
 if g:sel=greedy(E,V,k)
 else:sel=dyn(E,basis(V)[0],k)
 E=[E[i] for i in sel]
 pl,V=generate(E);picks=pl[:]
 # order primes by iteratively deleting low degree variables, also add all available triples
 A=all_list('/tmp/pt_momentX')
 S=set(pl)
 E=[e for e in A if all(support(x)<=S for x in e)]
 pl,V=generate(E)
 print(k,pl,len(E),flush=True)
 top=[];W=V
 while len(top)<len(pl):
  cnt=[sum(bool((a|b)>>i&1) for a,b in W) for i,p in enumerate(pl)]
  i=min([i for i in range(len(pl)) if i not in top],key=lambda i:(cnt[i],-i))
  top=[i]+top
  W=[(a,b) for a,b in W if not((a|b)>>i&1)]
 def permute(x):
  return sum(1<<i for i,j in enumerate(top) if (x>>j)&1)
 W=[(permute(a),permute(b)) for a,b in V]
 with open('/tmp/pt_op%d'%k,'w') as f:
  print(k,len(E),file=f)
  for e,w in zip(E,W):print(*e,*w,file=f)
def calc(k,p,q,d=0.3,prec=1000):
 v=[[int(x) for x in l.split()] for l in open('/tmp/pt_op%d'%k).readlines()[1:]]
 a,b=np.array([l[-2:] for l in v],dtype=np.uint64).T
 n=len(v)
 y=np.ones(n);cut=np.zeros((0,n));feas=False
 for i in range(18):
  weights=np.rint(prec*y).astype(int)
  cmp=(sum(weights)*p+q-1)//q
  dat=f'{k} {n}\n'+'\n'.join(' '.join(map(str,l+[w])) for l,w in zip(v,weights))
  print(i,weights.min(),weights.max(),sum(weights),cmp,flush=True)
  r=subprocess.run(['build/pt_freq',str(cmp if i else cmp+prec*2),'w'],input=dat,text=True,stdout=subprocess.PIPE,check=True)
  if not r.stdout:
   print("PASS",i,k,p,q,flush=True)
   with open('/tmp/pt_freq_%d_%d_%d'%(k,p,q),'w') as f:print(dat,file=f)
   return
  bad=np.array([list(map(int,l.split())) for l in r.stdout.splitlines()],dtype=np.uint64)
  bad=bad[bad[:,0].argsort()[:20000]]
  x=bad[:,1:2];print("bad",len(x),bad[0,0],flush=True)
  rows=((np.bitwise_count(a&x)|np.bitwise_count(b&x))%2==0)
  cut=np.vstack([cut,rows])
  res=so.linprog([0]*n+[-1],A_ub=np.c_[-cut,np.ones(len(cut))],b_ub=np.zeros(len(cut)),A_eq=[np.r_[np.ones(n),0]],b_eq=[n],bounds=[(1-d,1+d)]*n+[(0,None)],method="highs")
  print("opt",res.x[-1]/n,flush=True)
  if res.x[-1]+1e-7<n*p/q:return
  y=res.x[:-1]
if __name__=='__main__':
 k=int(sys.argv[1])
 if len(sys.argv)==2:setup(k)
 else:calc(k,int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]))

