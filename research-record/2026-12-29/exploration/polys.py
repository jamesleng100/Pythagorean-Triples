import sympy as s
from smooth import edges
x,y,z=s.symbols('x y z')
def polys1():
 c=(y+x*x)/z
 w=z*(y+x*x)-x**3*y
 v=z*(y*z+x**3)-x*x*y*w
 u=(z*(z+x*x*y)-x**3*w)/y
 t=(v*(z+x*x*y)-x**3*y*z)/w
 F={2:x,3:y,5:z,7:w,11:u,13:v,17:t}
 def f(a):
  return s.prod(F[p]**i for p,i in s.factorint(a).items())
 eq=[]
 for _,a,b,d in edges(17,200):
  v=s.cancel(f(a)+f(b)-c*f(d)).as_numer_denom()[0]
  if v!=0:
   v=s.Poly(v,x,y,z).terms_gcd()[1].as_expr()
   eq.append(v)
 return eq,F
if __name__=='__main__':
 import sys,time
 eq,F=polys1()
 S=s.symbols('S')
 for v in eq:print(s.factor(v))
 for p in map(int,sys.argv[1:]):
  tt=time.time()
  g=s.groebner(eq+[S*x*y*z-1],S,x,y,z,order='grevlex',modulus=p)
  print(time.time()-tt,p,len(g),g if len(g)<12 else g[-3:])
