"""Search for weighted energy inequalities for characters of order 3 or 4."""
from order_inputs import *
from time import time
import os
def optimize(n,k,goal,power=.33,cycles=20,save=None,extra=0):
    P,E=make(n,k)
    fn='/tmp/cube-score' if k==3 else '/tmp/order-search'
    design=np.array([[[fac(v).get(p,0) for p in P] for v in t] for t in E],np.int16)
    D=design[:,:2]-design[:,2:3]
    m=len(E)
    costs=np.array([[((9 if i==j==0 else 4 if i==0 or j==0 or i==j else 0) if k==3 else 0 if 2 in (i,j,(i-j)%4) else (1+(i==j==0))) for j in range(k)] for i in range(k)],np.int8)
    cut=np.zeros((0,m),dtype=np.int8)
    v=np.ones(m);L=1000;best=0
    for t in range(cycles):
        W=np.rint(L*v).astype(int);T=int(np.ceil(goal*sum(W)-1e-7))
        used=T+(extra if t==0 else 0)*L
        print('round',t,'n',n,'m',m,'total',sum(W),'target',T,'cut',len(cut),'range',W.min(),W.max(),flush=True)
        res=subprocess.run([fn,str(k),str(used),'350000'],input=dat(P,E,W),stdout=subprocess.PIPE,text=True,check=True)
        if not res.stdout.strip():
            new=goal
        else:
            rows=np.fromstring(res.stdout,dtype=np.int64,sep=' ').reshape(-1,n+1)
            new=rows[:,0].min()/sum(W)
        if new>best:
            print('best',round(new,6),flush=True)
            best=new
            if save:Path(save).write_text(dat(P,E,W))
        if new>=goal-1e-9:
            print('PASS',goal,flush=True)
            return True
        R=rows[rows[:,0].argsort()[:5000]]
        coeffs=(R[:,1:].astype(np.int32)@D.reshape(-1,n).T)%k
        more=costs[coeffs[:,::2],coeffs[:,1::2]]
        assert (more@W==R[:,0]).all()
        cut=np.unique(np.vstack((cut,more)),axis=0)
        sol=linprog([0]*m+[-1],A_ub=np.column_stack((-cut,np.ones(len(cut)))),b_ub=np.zeros(len(cut)),A_eq=[np.r_[np.ones(m),0]],b_eq=[m],bounds=[(1-power,1+power)]*m+[(0,None)],method='highs')
        print('LP',-sol.fun/m,flush=True)
        if -sol.fun/m<goal-1.e-6:return False
        v=sol.x[:-1]
    return False
if __name__=='__main__':
 n,k,goal,power=sys.argv[1:5]
 optimize(int(n),int(k),float(goal),float(power),save='/tmp/opt-'+n+'-'+k+'-'+goal)

