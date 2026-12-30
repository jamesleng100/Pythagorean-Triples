from res import *
B=pickle.load(open('Bs.pkl','rb'))
def run():
 L=[]
 for i,j in [(8,j) for j in [13,4,6,0,2,9,11,1,5,14,3]]+[(13,i) for i in [4,6,2,9]]:
  p=B[i].resultant(B[j]).terms_gcd()[1]
  L.append(p)
  print(i,j,p.degree(),p.LC(),p.TC(),p.content())
  if len(L)>1:print('gcd',reduce(lambda f,g:f.gcd(g),L).factor_list()[1])
  with open('r2.pkl','wb') as fw:pickle.dump(L,fw)
 return L
if __name__=='__main__':run()
