from res import *
X=s.Poly(x,x)
def get(L):
 return reduce(lambda f,g:f.gcd(g),L)
def bad(L,indices=None):
 G=get(L)
 L=[p.exquo(G) for p in L]
 d=0
 if indices is None:indices=list(range(len(L)))
 for i,j in combinations(indices,2):
  D=L[i].resultant(L[j]);d=math.gcd(D,d)
  print(i,j,'gcd',len(str(abs(d))),d if len(str(abs(d)))<80 else '-',flush=True)
  if d and abs(d)<10**30: print('factor',s.factorint(d),flush=True)
  if d==1:return d
 return d
if __name__=='__main__':
 L=pickle.load(open('r2.pkl','rb'))
 print(get(L).factor_list())
 d=bad(L,[0,2,14,1,8,10,11])
