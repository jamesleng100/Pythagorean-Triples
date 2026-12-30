from pathlib import Path
s=Path(__file__).with_name('apgridcost.py').read_text()
s=s[:s.index(" add(['z']")]+r'''
 add(['scale'],base.copy(),0.)
 M=np.array(V).T;cost=np.array(wt)
 # de Bruijn states first/last 4 middle bits and two pairs of boundary bits
 z=np.arange(2048)
 idx3=(z>>5&7)+(z>>1&7)*8+(z>>8&7)*64
 I=np.full(512,-1)
 for i,o in enumerate(Q[0]):I[o]=i
 assert min(I)>=0
 outnum=np.sum([(z>>i)&1 for i in range(5)],axis=0)
 out0=np.sum([(z>>(i+1))&1 for i in range(3)],axis=0)
 def state(z,k):
  return (z>>k&15)+16*(z>>(5+k)&3)+64*(z>>(8+k)&3)
 pot=[{} for i in range(len(z))]
 cache={}
 cols=[]
 for i in range(256):
  def flip2(i): return (i>>1)+(i&1)*2
  def flip4(i):return flip2(i>>2)+4*flip2(i&3)
  R1=lambda i:(i&15)+64*(i>>4&3)+16*(i>>6&3)
  R2=lambda i:flip4(i&15)+16*flip2(i>>4&3)+64*flip2(i>>6&3)
  a=min(i,R1(i));b=min(R2(i),R1(R2(i)))
  if a>=b:continue
  v=np.zeros(256,np.int64)
  v[i]=v[R1(i)]=1;v[R2(i)]=v[R1(R2(i))]=-1
  if v.tobytes() in cache:continue
  cache[v.tobytes()]=1
  cols.append(v[state(z,0)]-v[state(z,1)])
  ztags.extend([['charge',i,1],['charge',i,-1]])
 P=np.zeros((len(z),len(cols)*2),np.int64)
 P[:,::2]=np.array(cols).T;P[:,1::2]=-P[:,::2]
 A=np.vstack([M[hs[1]:],M[I[idx3]]])
 B=np.vstack([np.zeros((n-hs[1],P.shape[1]),int),P])
 X0=np.hstack([A,B]);C0=np.r_[np.zeros(n-hs[1],np.int64),norm*(outnum<3)]
 C0[-len(z):]+=int(sys.argv[6])*(outnum>3)
 # extra score for C>3 uses 1/8 units
 N=int(sys.argv[5])
 cost*=1 if N else .0000001
 cost[-1]=0 if N else 1
 jscale=len(cost)-1
 if N:
  C0-=X0[:,jscale]*N;X0[:,jscale]=0
 cost=np.r_[cost,np.ones(P.shape[1])*(.00001 if N else 0.000000001)]
 print('problem',X0.shape,flush=True)
 opts=dict(primal_feasibility_tolerance=1e-8,dual_feasibility_tolerance=1e-8)
 for rr in range(rounds):
  sol=linprog(cost,-ss.csc_matrix(X0),-C0,method='highs',options=opts)
  if not sol.success:print(sol.message);break
  X=sol.x
  M=X0;base=-C0
  keep=np.where(X>1e-7)[0];m=len(keep)
  print('active',rr,m,'obj',sol.fun,'scale',X[jscale],'max error',min(M@X+base),flush=True)
  if not N:return
''' + s[s.index('  # exact reconstruction'):].replace("cost=np.array(wt)*0.7+0.1/(X+.008)**.88","cost=cost*0.7+0.1/(X+.008)**.88").replace("'/tmp/pt_G'","'/tmp/pt_B'+sys.argv[6]+'_'")
exec(s)

