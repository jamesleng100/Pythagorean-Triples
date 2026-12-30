from apqsmall import *
import subprocess,random,os
def run(T,mode=1,b=40000):
 r=subprocess.run(['/tmp/pt_core5',str(mode),str(b)],input=''.join(f'{x} {y} {z}\n' for x,y,z in T),capture_output=True,text=True)
 return r.stdout.split()
def cheapgraph(N,P,k):
 H,T=generate(N,P,k,1)
 return sorted(T,key=lambda t:t[1])
def shrink(T,mid,name):
 w=run(T,1,100000)
 print('start',w,flush=True)
 if w[0]!='UNSAT':return
 cap=int(w[4])
 for size in [12,5,2,1]:
  order=list(range(len(T)))
  random.shuffle(order)
  cs=Counter(project(t)[0] for row in T for t in row)
  order.sort(key=lambda i:min(cs[project(t)[0]] for t in T[i]))
  keep=set(range(len(T)))
  for i in range(0,len(T),size):
   test=keep-set(order[i:i+size])
   X=[row for j,row in enumerate(T) if j in test]
   w=run(X,1,min(2*cap+1500,mid))
   if w[0]=='UNSAT':
    cap=int(w[4]);keep=test
    save(X,name)
  T=[row for j,row in enumerate(T) if j in keep]
  print(size,run(T),flush=True)
if __name__=='__main__':
 random.seed(4)
 T=[tuple(map(int,s.split())) for s in open('/tmp/pt_223')]
 shrink(T,18000,'/tmp/pt_basis')
