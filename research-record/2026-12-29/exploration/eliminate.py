from polys import *
c=(y+x*x)/z
def small():
 eq,F=polys1()
 w,u,v,t=F[7],F[11],F[13],F[17]
 eqs=[
  y**2*w+x**4-z*(z+x*x*y),
  y**2*v+x**2*u-z*z*(y+x*x),
  w*u+x*x*y*y-z*(y*z+x**3),
  (y+x*x)*(v*(z+x*x*y)-x**3*y*z)-z*w*(y*z+x**3),
  (y*w+x*x*z*u)*w-(z+x*x*y)*(v*(z+x*x*y)-x**3*y*z)]
 return [s.Poly(s.cancel(r).as_numer_denom()[0],x,y,z).terms_gcd()[1].as_expr() for r in eqs]
if __name__=='__main__':
 eq=small()
 for i,r in enumerate(eq):
  print(i,s.degree(r,z),s.Poly(r,z))
 print('results')
 for i in range(1,len(eq)):
  v=s.resultant(eq[0],eq[i],z)
  print(i,s.factor(v))
