from score5 import *
from pathlib import Path
n=22
k=5
P,E=make(n,k)
U=np.loadtxt('/tmp/wit22',dtype=np.int32)[:,1:]
score=np.array([1394,947,223,361,0],dtype='int64')
m=len(E)
for i in range(8):
 R=score[design(P,E,k,U)]
 delta=int(sys.argv[1])
 sol=linprog(np.r_[np.zeros(m),1],A_ub=np.vstack([np.column_stack([-R,np.zeros(len(R))]),np.column_stack([np.eye(m),-np.ones(m)]),np.column_stack([-np.eye(m),-np.ones(m)])]),b_ub=np.r_[-np.full(len(R),(100+delta)*m),np.ones(m),-np.ones(m)],A_eq=[np.r_[np.ones(m),0]],b_eq=[m],bounds=(0,None),method='highs')
 print('rows',len(U),'radius',sol.x[-1],flush=True)
 w=np.rint(sol.x[:-1]*1000).astype(int)
 s=dat(P,E,w)
 Path('/tmp/ap5-w%d'%i).write_text(s)
 T=sum(w)*101
 r=subprocess.run(['/tmp/order5b','5',str(T),'2000'],input=s,capture_output=True,check=True,text=True)
 print(r.stderr,flush=True)
 if not r.stdout.strip():
  print('PASS',i,T,flush=True);break
 A=np.loadtxt(r.stdout.splitlines(),dtype=int,ndmin=2)
 print('new',len(A),A[:,0].min()/sum(w),flush=True)
 assert np.all(score[design(P,E,k,A[:,1:])]@w==A[:,0])
 U=np.vstack([U,A[:,1:]])

