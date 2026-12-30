"""Satisfiability checks for arrays of forbidden monochromatic triples.
Proof certificates require a separate independent check.
"""
import ctypes as ct
from time import monotonic
import numpy as np

def run(E,limit=1000,more=()):
    V,I=np.unique(E.ravel(),return_inverse=True)
    I=I.reshape(-1,3)
    script=['(set-logic QF_UF)',f'(set-option :timeout {limit})']
    script.extend(f'(declare-const x{i} Bool)' for i in range(len(V)))
    script.append(f'(assert x{np.argmax(np.bincount(I.ravel()))})')
    for a,b,c in I:
        script.append(f'(assert (or x{a} x{b} x{c}))')
        script.append(f'(assert (or (not x{a}) (not x{b}) (not x{c})))')
    script.extend(more)
    script.append('(check-sat)')
    script='\n'.join(script)
    z3=ct.CDLL("libz3.so.4")
    def declare(name,returntype,*argtypes):
        f=getattr(z3,name)
        f.argtypes=argtypes
        f.restype=returntype
        return f
    v=ct.c_void_p; c=ct.c_char_p
    cfg=declare('Z3_mk_config',v)()
    ctx=declare('Z3_mk_context',v,v)(cfg)
    declare('Z3_del_config',None,v)(cfg)
    t=monotonic()
    result=declare('Z3_eval_smtlib2_string',c,v,c)(ctx,script.encode()).decode().strip()
    declare('Z3_del_context',None,v)(ctx)
    print(len(V),len(E),round(len(E)/len(V),3),result,round(monotonic()-t,3),flush=True)
    return result
if __name__=='__main__':
    from both_directions import *
    for M in range(10000,26000,500):
        E=core(graph(M),4)
        print('M',M,flush=True)
        if len(E):run(E,2000)
