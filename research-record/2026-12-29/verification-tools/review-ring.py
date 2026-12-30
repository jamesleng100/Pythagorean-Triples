exec(open('/tmp/review-fifths-grid.py').read().split('from itertools import combinations')[0])
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import bellman_ford, NegativeCycleError
from scipy.optimize import linprog
n=8**4
idx=np.arange(n*8)
letters=[[int((i>>j)&1) for j in range(3)] for i in range(8)]
def edgecost(e):
 x=[letters[(e >> (3*i))&7] for i in range(5)]
 return scores[0][tuple(y[j] for j in range(3) for y in x[1:4])],sum(y[1] for y in x)
cost,count=np.asarray([edgecost(v) for v in idx]).T
bad=count!=3
u=idx//8;v=idx%n
A=csr_matrix((np.r_[np.ones(n*8),-np.ones(n*8)],(np.r_[u,v],np.r_[idx,idx])),shape=(n,len(idx)))
from scipy.sparse import vstack
def solve(w):
 opt=linprog(cost,A_eq=vstack([A,csr_matrix(w)]),b_eq=np.r_[np.zeros(n),1],method='highs')
 print('opt',opt.success,opt.fun,'mult',8*111072/opt.fun)
 inds=np.where(opt.x>1.e-8)[0]
 print('support',len(inds),[(str(oct(int(u[i]))[2:]),int(cost[i]),int(count[i]),np.round(opt.x[i],3)) for i in inds[:18]])
 h=opt.eqlin.marginals[:n]
 print('pot vals subset',len(np.unique(h)),min(h),max(h))
 return h
if __name__=='__main__':
 for w in (bad,count<3,count>3,abs(count-3)):h=solve(w)
