import sys,inspect,os
sys.path.insert(0,'exploration')
# Instrument the LP search, retaining only arithmetic output after discovery.
path='exploration/ptbell.py'
src=open(path).read().replace("Path(__file__).with_name('apgridcost.py')","Path('exploration/apgridcost.py')").replace("exec(s)","")
exec(src)
s=s.replace('L=[rect(3,3),sheet(2,rect())]', 'L=[rect(3,3),sheet(2,rect()),sheet(0,rect())]').replace(" add(['scale']"," add(['b2'],term(2,sum(R[2].all(edge) for edge in edges_on(R[2].S))),4.)\n add(['scale']")
s=s.replace("sheet(0,rect())]", "sheet(0,rect()),rect()|{c,c+b,d,d+a,e,f+b}]")
s=s.replace(" add(['scale']", " add(['b3'],term(3,sum(R[3].all(edge) for edge in edges_on(R[3].S))),4.)\n add(['scale']")
a=s[:s.index(" for rr in range(rounds):")].replace(".0000001",".0001").replace("0.000000001","0.000001")
b=s[s.index("  # exact reconstruction"):]
extension=r'''
 from scipy.sparse.csgraph import maximum_flow, breadth_first_order
 from scipy.sparse import csr_matrix
 # plus strip offsets, bit i represented by sx+50*sy
 strip=[0,1,2,3,4,-49,-48,-47,51,52,53]
 offsets=[1,50,51,-49]  # plus reverse
 def make_ineq(F,K):
  t=lambda ids:sum( ((z>>j & 1)<<i) for i,j in enumerate(ids))
  l=t(F);r=t(K)
  w=len(F)
  return l&r,(1<<w)-1-l
 def best(P,Q,width,mu):
  # maximum weight upward closed set
  W=1<<width;s=W; t=W+1
  diff=np.bincount(P,mu,minlength=W)-np.bincount(Q,mu,minlength=W)
  A=np.zeros((W+2,W+2),np.int32)
  A[s,:W]=np.rint(np.maximum(diff,0)*1e6)
  A[:W,t]=np.rint(np.maximum(-diff,0)*1e6)
  for i in range(width):
   k=np.arange(W);k=k[(k&(1<<i))==0]
   A[k,k+(1<<i)]=10000000
  A=csr_matrix(A)
  mf=maximum_flow(A,s,t)
  residual=A-mf.flow;residual.eliminate_zeros()
  active=set(breadth_first_order(residual,s,return_predecessors=False))
  active.discard(s)
  vals=np.zeros(W,dtype=int)
  for u in active: vals[u]=1
  return vals,sorted(u for u in active if not any(u>(v:=u^(1<<i)) and v in active for i in range(width)))

 def flipcode(A,sx,sy):
  out=[]
  for i in A:
   v=strip[i];x=v%50; y=v//50
   out.append(strip.index((4-x if sx else x)+50*(-y if sy else y)))
  return out
 tests=[]
 for d in offsets:
  F=[k for k,p in enumerate(strip) if p+d in strip]
  K=[strip.index(strip[k]+d) for k in F]
  tests.append((F,K,[make_ineq(flipcode(F,sx,sy),flipcode(K,sx,sy)) for sx,sy in it.product([0,1],repeat=2)]))
 print('tests',[len(F) for F,_,_ in tests])
 added=set()
 code=np.where((z<=z))[0]
 unique=np.unique(X0[-len(z):],axis=0,return_index=True)[1]
 print('rows',len(unique))
 sel=np.r_[np.arange(len(C0)-len(z)),unique+len(C0)-len(z)]
 for rr in range(rounds):
  sol=linprog(cost,-ss.csc_matrix(X0[sel]),-C0[sel],method='highs-ds',bounds=(0,10000),options=opts)
  if not sol.success:print(sol.message);break
  X=sol.x
  M=X0;base=-C0
  keep=np.where(X>1e-7)[0];m=len(keep)
  print('active',rr,m,'obj',sol.fun,'scale',X[jscale],'max error',min(M@X+base),flush=True)
  mu=np.zeros(len(z));mu[unique]=-sol.ineqlin.marginals[-len(unique):]
  cols=[]
  for F,K,section in tests:
   PP,QQ=zip(*section)
   vals,minimal=best(np.concatenate(PP),np.concatenate(QQ),len(F),np.tile(mu,4))
   diff=2*sum(vals[P]-vals[Q] for P,Q in section)
   if np.dot(diff,mu)>1e-5 and diff.tobytes() not in added:
    added.add(diff.tobytes())
    print(F,K,minimal,np.dot(diff,mu),flush=True)
    cols.append(np.r_[np.zeros(len(C0)-len(z),np.int64),diff])
    ztags.append(['strip',F,K,list(map(int,minimal))])
    cost=np.r_[cost,1e-4*len(F) if not N else len(F)]
  Dtags=[['scale'],ztags]
  with open('/tmp/review-full-'+str(sys.argv[1])+'.json','w') as of:
   json.dump(dict(shapes=[U.V for U in R],terms=[(ztags[i],X[i]) for i in keep]),of)
  if cols:
   X0=np.column_stack((X0,*cols))
   continue
  if not N:return
'''
exec(a+extension+b.replace('/tmp/pt_B','/tmp/review-apnew-'))

