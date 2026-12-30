import numpy as np
import scipy.sparse as sp
import scipy.optimize as so
from math import gcd
import sys, math, random, time
from collections import Counter
from APsearch import primes
def edges(P, maxN=10**12):
    t=[tuple(map(int,l.split())) for l in open('/tmp/APsorted')]
    ts=[(x,y,z) for r,x,y,z in t if r<=P and z<=maxN]
    return ts
def factor(x):
    k=3; D={}
    while k*k<=x:
        while x%k==0:
            D[k]=D.get(k,0)+1
            x//=k
        k+=2
    if x!=1:D[x]=D.get(x,0)+1
    return D
def model(ts):
    ps={}
    rows=[];cols=[];data=[]
    for i,t in enumerate(ts):
        for j,w in enumerate(t):
            for p,a in factor(w).items():
                rows.append(3*i+j)
                cols.append(ps.setdefault(p,len(ps)));data.append(a)
    A=sp.coo_matrix((data,(rows,cols)),shape=(3*len(ts),len(ps))).tocsr()
    B=(A[::3]-A[2::3]).tocsr();C=(A[1::3]-A[2::3]).tocsr()
    D=sp.vstack([B,C,B-C]).tocsr()
    return D.astype(float),list(ps)
def solve1(M,p,w=None,X0=None, maxiter=500, verbose=False):
    n,d=M.shape; n//=3
    T=M.T.tocsr()
    if X0 is None:X0=np.random.uniform(-np.pi,np.pi,size=d)
    wt=np.tile(w,3) if w is not None else 1
    def fun(x):
        phase=M @ x
        return np.sum(wt*np.cos(phase)), T @ (-wt*np.sin(phase))
    res=so.minimize(fun,X0,jac=True,method='L-BFGS-B',options={'maxiter':maxiter,'ftol':1e-10,'gtol':1e-6})
    return res.fun/(n if w is None else w.sum()), np.mod(res.x+np.pi,2*np.pi)-np.pi, res.nit
if __name__=='__main__':
    P=int(sys.argv[1]); N=int(sys.argv[2]); rest=int(sys.argv[3])
    ts=edges(P,N)
    M,p=model(ts)
    print(len(ts),len(p),M.nnz,flush=True)
    opt=0
    for i in range(rest):
        v,x,it=solve1(M,p)
        print(i,v,it,flush=True)
        if v<opt:
            opt=v
            print("values",list(zip(p,x.round(2).tolist()))[:28],flush=True)

