from pathlib import Path
import sys
s=sys.stdin.read()
def insert(name):
    return Path(__file__).with_name(name).read_text()+'\n'
def sub(a,b,w):
    global s
    i=s.index(a)
    j=s.index(b,i)
    s=s[:i]+w+s[j:]
sub(r'\subsection{An additive test}',r'\subsection{Principal units}','')
s=s.replace('with right side zero for an infinite image. In particular a',r"""with right side zero for an infinite image. If $A'=B'$ the
same bound holds for $\pi f(r_1)+\sigma g(r_2)=b$ at any
fixed $b$, without restricting either value. In particular a""")
s=s.replace(r"""possible to obtain the assertion. For $r_1/r_2$, the compact""",r"""possible to obtain the assertion. For the sum condition take
the same characters on the common target, separating the $n$
specified first values. The condition that two allowed outputs
sum to the prescribed point is again closed, by compactness of
the lift parameters. Each allowed second output specifies only
one first target, giving the same estimate by conditioning.
For $r_1/r_2$, the compact""")
s=s.replace(r'\ref{lem:defadd}',r'\ref{lem:defatom}')
sys.stdout.write(s)
