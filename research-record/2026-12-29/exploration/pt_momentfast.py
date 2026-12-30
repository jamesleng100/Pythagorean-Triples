from pt_moment import *
def R(P):
 return setxor([P,[]])
def sol(E,fun):
 dat=[]
 ix={}
 for x,y,z in E:
  a,b,c=map(support,(x,y,z))
  row=fun(a^c,b^c)
  dat.append([ix.setdefault(k,len(ix)) for k in row])
 it=sorted(ix,key=lambda s:sorted(s,reverse=True))
 ren={ix[k]:i for i,k in enumerate(it)}
 print(len(dat),len(ix),flush=True)
 table={}
 for i,row in enumerate(dat):
  r=sum(1<<ren[j] for j in row)
  s=1<<i
  while r>1:
   n=r.bit_length()
   if n in table:
    q,t=table[n]
    r^=q
    s^=t
   else:
    table[n]=(r,s)
    break
  if r==1:
   print('solved',i,s.bit_count())
   return [e for j,e in enumerate(E[:i+1]) if (s>>j)%2]
 print("no",len(table))
def gen(u,v):
 p=P(u,v)
 a={frozenset([r+1000000000 for r in d]) for d in p}
 return {x|y for x in p for y in a}
if __name__=='__main__':
 E=all_list()
 print(sol(E,P))

