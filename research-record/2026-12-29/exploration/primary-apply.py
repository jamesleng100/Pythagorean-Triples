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
sub(r'Here $V$ is a rational vector space. We need both',r'Convergence in this section',r"""Here $V$ is a rational vector space. We allow all maps to vary
with $N$ subject to a fixed bound on the number of defect values.
""")
sub(r'either be a fixed map of finite defect',r'The set of solutions of',r"""have finite defect with the indicated bound. """)
s=s.replace(r'For a varying homomorphism $u:D\to\mathbb R$, put',r'For a varying map $u:D\to\mathbb R$ with the same bound, put')
sub(r'It suffices to work with the two scalar cases of',r'Regard their elements',r"""For the equality claim embed the countable rational span of the
data in $\mathbb R$ as a rational vector space. This preserves
the defect bound and the hypothesis. Suppose the event in
\eqref{eq:ldapprox} gives sets $E_N$ of size $\gg N^2$ along
a subsequence. """)
s=s.replace('For a fixed map of finite defect, restrict to a subset of','Restrict to a subset of').replace('legs are all fixed. Absorb these','legs are all fixed for each $N$. Absorb these')
s=s.replace('For each $N$ take a finite ordered list of homomorphisms','For each $N$ take a finite ordered list of maps').replace(r'$a_{i,j}\in V_j$ for $i=1,2,3$. Write',r"""$a_{i,j}\in V_j$ for $i=1,2,3$. Assume a fixed bound on the
number of possible \emph{joint} defect values of $(u_j)_j$.
Write""").replace('a single real homomorphism and three constants by taking their','a single real map and three constants by taking their').replace('sums with weights $t^j$, $t>0$. At any pair','sums with weights $t^j$, $t>0$. The joint defect bound still\napplies. At any pair')
s=s.replace(r'characteristic zero. Let $\lambda:D\to R^\times$ be a homomorphism',r"""characteristic zero. Let $\lambda:D\to R^\times$ have a fixed
bound on the number of defect values""")
sub(r'\subsection{The two additive tests}',r'\subsection{Principal units}',insert('primary-additive.tex'))
sub(r'Put $\Gamma=\langle g(D)\rangle$ and let $B\le\Gamma$',r'\subsection{The global conclusion}',insert('primary-minimal.tex'))
sys.stdout.write(s)
