import ideal
ideal.P=0
from ideal import *
import sympy as s
import time,pickle
x,y,z=s.symbols("x y z")
def polynomials():
 return [s.Poly.from_dict({tuple(((v>>(6*i))&63) for i in [2,1,0]):a for v,a in r.items()},z,y,x,domain=s.ZZ) for r in initial()]
def results():
 t=time.time();F=polynomials();print('F degrees',[(v.degree_list(),v.total_degree()) for v in F])
 B=[F[0].resultant(u).terms_gcd()[1] for u in F[1:]]
 for v in B:print('B',v.degree_list(),v.total_degree(),v.LC())
 print('step1',time.time()-t)
 L=[]
 for i,j in combinations(range(len(B)),2):
  p=B[i].resultant(B[j]).terms_gcd()[1]
  L.append(p)
  print(i,j,time.time()-t,p.degree(),p.LC(),p.TC(),p.content(),p.eval(1),p.eval(4))
  if len(L)>1:print('gcd',reduce(lambda f,g:f.gcd(g),L).factor_list()[1])
  with open('res.pkl','wb') as fw:pickle.dump(L,fw)
 return L
if __name__=='__main__':results()
