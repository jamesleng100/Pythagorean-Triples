import numpy as np
import math,itertools,sys
def prepare(k):
 C=np.loadtxt('/tmp/t%d'%k,dtype=int)[:,:-1]
 def norm(i):return min(i%k,(-i)%k)
 keys={}
 M=np.zeros((k,k),int)
 for a,b in itertools.product(range(k),repeat=2):
    key=tuple(sorted(map(norm,[a,b,a-b])))
    M[a,b]=keys.setdefault(key,len(keys))
 n=len(keys)
 L=np.bincount(M.flatten())
 S=np.zeros((n,n))
 for a,b in itertools.product(range(k),repeat=2):
    for i,j in itertools.product(range(k),repeat=2):
        S[M[a,b],M[i,j]]+=math.cos(2*math.pi*(a*i-b*j)/k)
 F=(C@np.diag(1/L)@S)/(k**4)
 return F,M,keys
if __name__=='__main__':
 for arg in sys.argv[1:]:
    k=int(arg)
    F,M,keys=prepare(k)
    np.set_printoptions(suppress=True,precision=5)
    print(k,len(F),np.linalg.matrix_rank(F))
    print('max',F.max(axis=0))
    print('min',F.min(axis=0))
    print('maximizers',F[F.argmax(axis=0)])
    if len(F)<=20:print(F)
    else:print(F[np.argsort(F[:,0])[-3:]])
