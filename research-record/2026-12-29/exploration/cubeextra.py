from cube import *
from itertools import product
def vmat(c,i):
    # i=0 perpendicular (planes p along z indices), C in q; i=1 perpendicular q=x ⇒ A from p, i=2 perp r=y ⇒ B
    if i==0:return [states[j][1] for j in c[1]]
    if i==1:return [states[j][0] for j in c[0]] # z,y with plane (q) indexed by z,y
    return [states[j][1] for j in c[0]]
def section(c,i):
    M=vmat(c,i)
    if i!=0:M=list(zip(*M)) # q=(B_z varies z, C varies y), complement S should be z,y; DON'T transpose?
    return M
def flat(M):return tuple(x for row in M for x in row)
def sym(S):
    for p,q in product(permutations(range(3)),repeat=2):
        for s in [1,-1]:
            for t in [0,1]:
                yield (tuple(p),tuple(q),s,t)
def oppclasses():
    classes={}
    for z in product(range(22),product([1,-1],repeat=4)):
        if z in classes:continue
        i,a=z
        k=len(set(classes.values()))
        for p,q,s,t in sym(None):
            if p[2]!=2 or q[2]!=2:continue
            A,B=states[i]
            A=tuple(s*A[m] for m in p)
            B=tuple(s*B[n] for n in q)
            M=tuple(s*a[2*m+n] for m in p[:2] for n in q[:2])
            if t:
                A,B=B,A
                M=(M[0],M[2],M[1],M[3])
            classes[idx[(A,B)],M]=k
    return classes

def opp(c,i,oc):
    p=c[i]
    M=vmat(c,i)
    def move(a,k):
        return tuple(x for j,x in enumerate(a) if j!=k)+(a[k],)
    for r,s in product(range(3),repeat=2):
        pm=tuple(M[j][k] for j in range(3) if j!=r for k in range(3) if k!=s)
        for z in p:
            a,b=states[z]
            # p=(A indexed by b i.e. columns , B indexed by a i.e. rows)
            if i==0:
                a,b=b,a
            # q=(B indexed by z rows, C indexed by y columns); r=(A indexed by z rows, C indexed by x columns)
            im=idx[(move(a,r),move(b,s))]
            yield oc[im,pm]
def tripclasses():
    oc=oppclasses()
    pc=perms()
    d=max(pc.values())+1;d2=max(oc.values())+1
    print('classes',d,d2)
    support=set();sups=set()
    for c in enum():
        pp=[tuple(sorted(pc[j,k] for j,k in combinations(u,2))) for u in c]
        ss=[tuple(sorted(opp(c,i,oc))) for i in range(3)]
        support.add(tuple(sorted([(p,s) for p,s in zip(pp,ss)])))
        sups.add((tuple(sorted(j for p in pp for j in p)),tuple(sorted(j for s in ss for j in s))))
    print('full cube classes',len(support),'summed',len(sups))
    return pc,oc,d,d2,sups,support
def check():
    pc,oc,d,d2,sup,support=tripclasses()
    import numpy as np
    from scipy.optimize import linprog
    def pcvec(x):return np.bincount(x,minlength=d)
    def ocvec(y):return np.bincount(y,minlength=d2)
    mat=np.stack([np.r_[pcvec(x)/9,ocvec(y)/81] for x,y in sup]).T
    p=prob()
    rhs=np.zeros(d+d2)
    for (i,j),v in pc.items():rhs[v]+=p[i]*p[j]
    for (i,x),v in oc.items():rhs[v+d]+=p[i]/16
    res=linprog(rhs,A_ub=-mat.T,b_ub=np.zeros(mat.shape[1]),bounds=(-1,1))
    print('sum dual',res.fun)
    if res.fun<-.00001:print('dual',res.x)
    else:
        r=linprog([0]*mat.shape[1]+[-1],A_eq=np.column_stack([mat,mat.mean(axis=1)]),b_eq=rhs)
        print('face measure',-r.fun)
    # directed i=oldest, independent pair of planes through any axis.
    def ordered(t):
        for i in range(3):
            (p,s)=t[i]; (q,v)=t[i-1];(r,w)=t[i-2]
            yield np.r_[pcvec(p)/3,(pcvec(q)+pcvec(r))/6,ocvec(s)/27]
    mat=np.stack([x for t in support for x in ordered(t)]).T
    rhs=np.r_[rhs[:d],rhs]
    res=linprog(rhs,A_ub=-mat.T,b_ub=np.zeros(mat.shape[1]),bounds=(-1,1))
    print('ordered dual',res.fun)
    if res.fun<-.00001:print('dual',res.x)
    else:
        r=linprog([0]*mat.shape[1]+[-1],A_eq=np.column_stack([mat,mat.mean(axis=1)]),b_eq=rhs)
        print('face measure',-r.fun)
if __name__=="__main__": check()

