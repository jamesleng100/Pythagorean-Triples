import json,sys
A='abcdefghi';B='abdefhijklm';w=50**4
U={i+j*50:A[3*j+i] for j in range(3) for i in range(3)}
U.update({i+j*50+w:'jklm'[2*j+i] for j in range(2) for i in range(2)})
def fmt(C):
 return ''.join(U[x] for x in C) or '_'
Z=json.load(open(sys.argv[1]))
print(Z['den'])
for (op,k,P,*t),c in [item for item in Z['terms'] if item[0][0]!='b']:
 if op=='p':
  print(c,k,fmt(P),'-',t[0],fmt(t[1]))
 else:
  A=t[0]
  m={x for C in A for x in C}
  print(c,k,'|'.join(fmt(C) for C in A),'>',fmt(sorted(m)),fmt(x+P for x in sorted(m)))
