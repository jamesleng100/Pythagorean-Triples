import inspect,sys
sys.path.insert(0,"checks")
import square_fifths
from square_fifths import *
t=inspect.getsource(square_fifths.verify_certificate)
t=t[:t.index('    if stability:')]
exec(t+'    return scores, D, cost, penalty,equalities,inequalities')
scores,D,c,p,k,j=verify_certificate(Path(sys.argv[1]))
print(D, c, p, k,j,Fraction(c*8+p*4,D*8))
for h in range(3):
 w=h+5
 # dynamic for sum over h+3 windows depending middle row bits only
 vals=Counter();mm={}
 for b in range(1<<w):
  dp={i:0 for i in range(16)}
  for t in range(w-2):
   new={}
   for i,wgt in dp.items():
    for j in range(4):
     s=((i&3)+(j%2)*4)+8*((b>>t)&7)+64*((i>>2)+(j//2)*4)
     n=((i&2)>>1)+2*(j%2)+4*((i>>3)+2*(j//2))
     new[n]=min(new.get(n,10**7),wgt+scores[s])
   dp=new
  lost=len({i%5 for i in range(w) if b>>i&1==0})
  gain=min(dp.values())
  mm[lost]=min(mm.get(lost,10**6),gain)
 print(h,mm)
