from torus import *
d=np.loadtxt('/tmp/sing5')
F=prepare(5)[0]
# Compute transform by solving linear equations in 5x5.
M=prepare(5)[1]
S=np.zeros((5,5));L=np.bincount(M.flatten())
for a,b in itertools.product(range(5),repeat=2):
 for i,j in itertools.product(range(5),repeat=2):
    S[M[a,b],M[i,j]]+=math.cos(2*math.pi*(a*i-b*j)/5)
P=d[:,:-2]@np.diag(1/L)@S/625
count=d[:,-2]
P[:,0]=0
P/=4
P[:,0]=(count/25)**2
assert np.allclose(P.sum(axis=1),count/25)
if __name__=='__main__':
 for t in range(15,7,-1):
    U=P[count==t];print(t,len(U),U.max(axis=0).round(4), np.max(U@np.array([[1,1,1,0,0],[13.94,9.47,2.23,3.61,0],[9,6.236,1.764,2.618,.382]]).T,axis=0).round(5))
