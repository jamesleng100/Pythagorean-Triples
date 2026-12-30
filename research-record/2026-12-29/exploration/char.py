from res import *
F=polynomials()
print('tangents')
for a,b,c in [(1,1,1),(4,9,25)]:
 jac=s.Matrix([[r.diff(t).eval({x:a,y:b,z:c}) for t in [x,y,z]] for r in F])
 print(jac)
 print('gcd minors',math.gcd(*(jac[list(rows),:].det() for rows in combinations(range(len(F)),3))))
for l in [1,-1,4]:
 B=[F[0].resultant(u).terms_gcd()[1].eval(x,l) for u in F[1:]]
 print('l=',l,'y candidates',reduce(lambda f,g:f.gcd(g),B).factor_list())
print('small field')
for p in variables(13):
 r=[]
 for a in range(1,p):
  for b in range(1,p):
   zl=[f.eval({x:a,y:b}).set_modulus(p) for f in F]
   if reduce(lambda x,y:x.gcd(y),zl).degree()==0:continue
   for c in range(1,p):
    if not any(v.eval(c) for v in zl):r.append((a,b,c))
 print(p,r)
