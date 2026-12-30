from importlib.machinery import SourceFileLoader
u=SourceFileLoader('ring','/tmp/review-ring.py').load_module()
from ring import *
def yident(width):
 upper=np.zeros(len(idx),np.int32);lower=upper.copy()
 for i in range(width):
  upper+=((idx>>(3*i))&3)<<(2*i)
  lower+=((idx>>(3*i+1))&3)<<(2*i)
 n=4**width
 return csr_matrix((np.r_[np.ones(len(idx)),-np.ones(len(idx))],(np.r_[upper,lower],np.r_[idx,idx])),shape=(n,len(idx)))
def ssolve(width):
 w=count<3
 V=yident(width)
 opt=linprog(3-count,A_ub=csr_matrix(cost-(8*111072)*(3-count)),b_ub=[0],A_eq=vstack([A,V,csr_matrix(w)]),b_eq=np.r_[np.zeros(n+V.shape[0]),1],method='highs-ds',options={'time_limit':150})
 print('width',width,'success',opt.success,opt.fun,flush=True)
 if not opt.success:return
 print('mult',1/opt.fun,opt.ineqlin.marginals)
 inds=np.where(opt.x>1.e-8)[0]
 print('support',len(inds),[(str(oct(int(u[i]))[2:]),int(cost[i]),int(count[i]),np.round(opt.x[i],3)) for i in inds[:10]])
 h=opt.eqlin.marginals[:n];j=opt.eqlin.marginals[n:-1]
 print('horizontal potentials',len(np.unique(h)),min(h),max(h),'vertical',len(np.unique(j)),min(j),max(j),flush=True)
 print('vertical',j[:15],flush=True)
 np.savez('/tmp/review-surf3-w%d.npz'%width,h=h,j=j,x=opt.x)
if __name__=='__main__':
 for width in range(2,5):
  ssolve(width)
