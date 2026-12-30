import numpy as np
from numpy.fft import rfft,irfft
rng=np.random.default_rng(47127)
for n in [16,32,64,128,256,512]:
 idx=np.arange(n)
 w=np.minimum(idx,n-idx)
 shift=np.cos(2*np.pi*idx[:n//2+1]/n)
 def val(z,grad=False):
  f=rfft(z)
  m=f.mean(axis=0)
  sq=(f.real**2+f.imag**2).mean(axis=0)
  s=.75+.25*shift
  if grad: return irfft((2*f*m.real+sq)*s)
  return np.sum(irfft(s*m.real*sq)[:,0])/n**2
 for d in [1,2,3,4]:
  best=1
  for rep in range(50):
   if rep==0: y=np.repeat(((w/n>.125).astype(int)+(w/n>.3125).astype(int))[None],d,0)
   else: y=rng.integers(3,size=(d,n))
   z=(y[:,None,:]==np.arange(3)[None,:,None]).astype(float)
   for it in range(180):
    g=val(z,True)
    beta=1-np.log(it+1)/np.log(182.)
    y=np.argmin(g+rng.normal(size=g.shape)*n*.16*beta,axis=1)
    zm=(y[:,None,:]==np.arange(3)[None,:,None]).astype(float)
    z=z*.82+zm*.18
   for _ in range(200):
    g=val(z,True)
    dif=np.sum(z*g,axis=1)-g.min(axis=1)
    i,j=np.unravel_index(np.argmax(dif),dif.shape)
    if dif.max()<1e-7: break
    z[i,:,j]=0
    z[i,g[i,:,j].argmin(),j]=1
   t=val(z)
   if t<best: best=t; bz=z.copy()
  print(n,d,best,[''.join(map(str,row)) for row in bz.argmax(axis=1)] if n<130 else '',flush=True)
