from res import *
F=polynomials()
print('F degrees',[(v.degree_list(),v.total_degree()) for v in F])
A=[]
for v in F[1:]:
 u=v.rem(F[0])
 a,b=[s.Poly(u.as_expr().coeff(z,i),y,x) for i in [0,1]]
 A.append((a,b))
B=[F[0].resultant(f).terms_gcd()[1] for f in F[1:]]
for i,j in combinations(range(len(A)),2):
 v=A[i][0]*A[j][1]-A[i][1]*A[j][0];B.append(v.terms_gcd()[1])
for i,u in enumerate(B):print(i,u.degree_list(),u.total_degree(),u.LC(),[(s.degree(p,x),s.degree(p,y),s.Poly(p,x,y).length()) for p,e in u.factor_list()[1]])
print('selected B polys',A[-1])
import pickle
with open('Bs.pkl','wb') as fw:pickle.dump(B,fw)
