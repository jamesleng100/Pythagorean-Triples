from fractions import Fraction as F
D=111072
for b in [2496,2640,2736]:
 # Define delta'=3−5a+eX where X≥cost coefficient 90055/9256.
 q=F(3*8*D+b,4992+b)
 print(b,q,float(q),float(117*q+890))
