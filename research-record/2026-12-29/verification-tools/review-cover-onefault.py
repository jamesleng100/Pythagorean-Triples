import ctypes as ct
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from math import prod
from functools import cache
from time import monotonic
rows=[tuple(map(int,l.split())) for l in Path('checks/square_cover.txt').read_text().splitlines()]
assert len(rows)==len(set(rows))==138
for x,y,z in rows:
 assert 0<x<z<y<=1500 and x*x+y*y==2*z*z
r=Q(31,25)
@cache
def rot(q):
 # Alphabet names use exact rational indices modulo fifth powers of r, normalized into [1,r^5).
 return f"x{q.numerator}_{q.denominator}"
def side(n):return tuple(rot(n*r**j) for j in range(5))
windows={frozenset(side(n)) for row in rows for n in row}
alphabet=sorted({x for w in windows for x in w})
assert len(windows)==115 and len(alphabet)==527
cnf=[]
def add(clause):cnf.append(tuple(clause))
def neg(x):return f"(not {x})"
faults=[]
for i,window in enumerate(sorted([sorted(w) for w in windows])):
 fault=f"bad_{i}"
 faults.append(fault);alphabet.append(fault)
 for triple in combinations(window,3): add((*triple,fault))
for u,v in combinations(faults,2):add([neg(u),neg(v)])

for row in rows:
 for shifted in zip(*(side(n) for n in row)):
  add(map(neg,shifted))
print(len(rows),len(windows),len(alphabet),len(cnf))
script=['(set-logic QF_UF)','(set-option :timeout 120000)']
script += [f'(declare-fun {x} () Bool)' for x in alphabet]
script += ['(assert (or '+' '.join(clause)+'))' for clause in cnf]
script += ['(check-sat)']
script='\n'.join(script)
Path('/tmp/review-cover-onefault.smt2').write_text(script)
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
print(declare('Z3_eval_smtlib2_string',c,v,c)(ctx,script.encode()).decode(),monotonic()-t)
declare('Z3_del_context',None,v)(ctx)
