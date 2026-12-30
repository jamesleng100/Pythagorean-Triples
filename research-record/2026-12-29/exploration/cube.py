from itertools import product,combinations,permutations
from collections import defaultdict,Counter
words=list(product([1,-1],repeat=3))
states=[(a,b) for a,b in product(words,repeat=2) if (sum(a)-sum(b))%3==0]
idx={x:i for i,x in enumerate(states)}
def rs(M):return tuple(sum(x)%3 for x in M)
def cs(M):return rs(list(zip(*M)))
def enum():
    third=defaultdict(list)
    for x in product(words,repeat=3):third[rs(x),cs(x)].append(x)
    for p in product(states,repeat=3):
        # signs A,B of each horizontal plane along axis a,b, indexed by b,a. Third C indexed a,b.
        A,B=zip(*p)
        for C in third[cs(B),cs(A)]:
            cb=list(zip(*C))
            q=[idx[t] for t in zip(zip(*B),C)]
            r=[idx[t] for t in zip(zip(*A),cb)]
            yield tuple(map(idx.__getitem__,p)),tuple(q),tuple(r)
def prob(z=1/12):
    return [(z/2 if a==b else (0.25-z)/2) if sum(a)%3==0 else 1/24 for a,b in states]
def perms():
    maps=[]
    for s,t in product(permutations(range(3)),repeat=2):
        maps.append([idx[tuple(tuple(x[i] for i in y) for x,y in zip(u,(s,t)))] for u in states])
    classes={}
    def key(i,j):
        A,B=states[i]; C,D=states[j]
        return min((tuple(sorted(zip(a,b))),tuple(sorted(zip(c,d)))) for x,y in [(A,C),(C,A)] for z in [0,1] for r in [1,-1] for a,b,c,d in [[tuple(s*r for s in k) for k in ((x,y,(B if x is A else D),(D if x is A else B)) if z else ((B if x is A else D),(D if x is A else B),x,y))]])
    trans=[[idx[tuple(tuple(r*z for z in v) for v in states[k][::s])] for k in t] for t in maps for s,r in product([1,-1],repeat=2)]
    for i,j in product(range(22),repeat=2):
        if (i,j) in classes:continue
        k=len(set(classes.values()))
        for m in trans:
            classes[m[i],m[j]]=classes[m[j],m[i]]=k
    return classes

def support():
    classes=perms()
    dim=max(classes.values())+1
    support=set();total=0
    for a in enum():
        support.add(tuple(sorted(classes[i,j] for u in a for i,j in combinations(u,2))));total+=1
    print('states',len(states),'total',total,'dim',dim,'generators',len(support))
    return classes,dim,support
def check():
    classes,dim,sup=support()
    import numpy as np
    from scipy.optimize import linprog
    mat=np.stack([np.bincount(x,minlength=dim) for x in sup]).T/9
    for z in [1/12,0,1/4,1/8,0.17,0.02,0.1]:
        p=prob(z)
        rhs=np.zeros(dim)
        for (i,j),v in classes.items():rhs[v]+=p[i]*p[j]
        # dual LP
        res=linprog(rhs,A_ub=-mat.T,b_ub=np.zeros(mat.shape[1]),bounds=(-1,1))
        print('same all prob',z,'min',res.fun)
        if res.fun<-.00001:
            print('dual',res.x)
        else:
            rp=linprog(np.zeros(mat.shape[1]),A_eq=mat,b_eq=rhs)
            print('primal feasible',rp.success)
            # max min across all variables
            r=linprog([0]*mat.shape[1]+[-1],A_eq=np.column_stack([mat,mat.mean(axis=1)]),b_eq=rhs)
            print('face measure',-r.fun)
if __name__=='__main__':check()

