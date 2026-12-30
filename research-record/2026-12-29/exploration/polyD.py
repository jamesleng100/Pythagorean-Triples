import itertools
from collections import Counter
def alltrip(S):
    for t in itertools.combinations_with_replacement(range(len(S)),3):
        if all(sum(Y)%3 for Y in zip(*(S[i] for i in t))): yield t

def maps(S,debug=False,extra=None):
    trips=list(alltrip(S))
    conj=[[t for t in trips if i in t] for i in range(len(S))]
    print('Vertices',len(S),'edges',len(trips))
    def rec(A):
        if len(A)==len(S):
            yield tuple(A[i] for i in range(len(S)));return
        choices=[]
        for i in range(len(S)):
            if i in A: continue
            op=[]
            for v in range(min(max(A.values(),default=-1)+2,3)):
                A[i]=v
                if not any(all(x in A for x in t) and sum(A[j] for j in t)%3==0 for t in conj[i]):op.append(v)
                del A[i]
            if not op:return
            if extra is not None:
                op=[v for v in op if extra(i,A,v)]
                if not op:return
            choices.append((len(op),i,op))
        _,i,op=min(choices)
        for v in op:
            A[i]=v
            yield from rec(A)
            del A[i]
    yield from rec({})

def makeD(n=3):
    return [t for t in itertools.product(range(3),repeat=n) if sum(t)%3]
def show(S):
    M=list(maps(S))
    print("count",len(M),Counter(tuple(sorted(Counter(m).values())) for m in M))
    for m in M[:20]:print(''.join(map(str,m)))
if __name__=="__main__":
    for S in [makeD(3),[x for x in makeD(3) if sum(x)%3==1],[(x,y) for x in range(3) for y in range(3) if x!=y],list(itertools.product(range(3),repeat=2))]:
        print(S)
        show(S)

