from order_inputs import *
from torus import prepare
import scipy.sparse as sps
def design(P,E,k,rows):
 M=prepare(k)[1]
 des=np.array([[[fac(v).get(p,0) for p in P] for v in t] for t in E],np.int16)
 D=des[:,:2]-des[:,2:3]
 coeffs=(rows@D.reshape(-1,len(P)).T)%k
 return M[coeffs[:,::2],coeffs[:,1::2]]
def fit(P,E,k,rows,doall=False,r=0.25):
 F,M,keys=prepare(k)
 C=design(P,E,k,rows)
 m,n=len(E),len(keys)
 score=np.array([13.94427191,9.47213595,2.23606798,3.61803399,0] if k==5 else [9,7,3,1,4,1,0])
 if doall:
    bound=np.maximum(1,score)
    D=sps.eye(n).tocsr()[C.reshape(-1)].reshape((len(rows),m*n))
    w=sps.kron(sps.eye(m),F)
    A=sps.vstack([sps.hstack([w,sps.coo_matrix((w.shape[0],1))]), sps.hstack([-D,np.ones((len(rows),1))])])
    b=np.r_[np.ones(w.shape[0]),np.zeros(len(rows))]
    sol=linprog(np.r_[np.zeros(m*n),-1],A_ub=A,b_ub=b,bounds=list(zip(np.maximum(0,score-r*bound),score+r*bound))*m+[(0,None)],method='highs')
    if sol.success:print('LP all',sol.x[-1]/m,flush=True)
    return sol
 else:
    for s in (score,np.array([139,94,22,36,0])/10,np.array([15,10,2,3,0])):
     vals=s[C]
     sol=linprog(np.r_[np.zeros(m),-1],A_ub=np.column_stack([-vals,np.ones(len(rows))]),b_ub=np.zeros(len(rows)),A_eq=[np.r_[np.ones(m),0]],b_eq=[m],bounds=[(1-r,1+r)]*m+[(0,None)],method='highs')
     print('LP',sol.x[-1]/m,'mean',vals.mean(axis=1).min(),flush=True)
if __name__=='__main__':
 n,k=int(sys.argv[1]),5
 P,E=make(n)
 rows=np.loadtxt('/tmp/wit'+str(n),dtype=int)[:,1:]
 for r in [.3,.7,1.]:
    fit(P,E,k,rows,False,r)
    fit(P,E,k,rows,True,r)

