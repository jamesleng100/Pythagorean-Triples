from math import gcd
def pf(n):
 l=list(range(n+1))
 for p in range(2,n+1):
  if l[p]==p:
   for j in range(p*p,n+1,p):
    if l[j]==j:l[j]=p
 return l
def run(n):
 f=pf(n)
 P=[p for p in range(2,n+1) if f[p]==p]
 def smooth(m,x):
  for p in P:
   if p*p>m:return m<=x
   if p>x:return False
   while m%p==0:m//=p
  return m<=x
 for p in P:
  if p<19:continue
  a=[];g=0
  for t in range(1,p,2):
   if smooth((p*p+t*t)//2, p-1):
    a.append(t);g=gcd(g,t)
    if g==1:break
  if not a or g>1:print('bad',p,a)
  if p<100:print(p,a)
if __name__=='__main__':run(40000)
