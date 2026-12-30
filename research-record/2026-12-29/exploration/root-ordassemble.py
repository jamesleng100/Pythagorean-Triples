from pathlib import Path
for suffix in ['linear','projective','transport','torsion']:
 p=Path('exploration/ordinary-'+suffix+'.tex')
 s=p.read_text()
 if suffix=='linear':
  s=s.replace('D_S','D(S)').replace('D_{S^c}','D(S^c)')
  s=s.replace('density. We first describe',r'''density. The next four sections prove arithmetic assertions
for the equation in \eqref{eq:originaltable} when the movement
of the monomials has the form of Section~\ref{sec:transport}.
For the application with trivial base the quotient of the
operator group by the compact kernel is simply $D$. Corrections
during the proof lead us to allow finite defect.

We first describe''')
 if suffix=='transport':
  s=s.replace('law. In the action on $K$-orbits',r'''law. The algebraic assertions use just the groups, actions,
finite-defect map and no-atom estimate. Only the final assertion
about $h(q,u)$ requires the cocycle of \eqref{eq:quasilift}.
In the action on $K$-orbits''')
 if suffix=='torsion':
  s=s.replace('the\\nconclusions of Theorem~\\ref{thm:ordtransport} hold in','the\\nalignment conclusion of Theorem~\\ref{thm:ordtransport} holds in')
  s=s.replace('thus has the finite-value property and its values on both','thus has the finite-value property and its values on both')
 Path('sections/ordinary-'+suffix+'.tex').write_text(s)
s=Path('exploration/root-homogeneous.tex').read_text()
s=s.replace(r'the rotation under the example of',r'the base rotation in the example of')
s=s.replace('positive-density subsequence of pairs','set of positive upper density of pairs')
s=s.replace('up to fixed-in-$x$ unit scalars','up to unit scalars independent of $x$')
s=s.replace(r'torsion-freeness. Conjugate',r'torsion-freeness. Conjugate')
s=s.replace(r'in the actual module, by torsion-freeness.',r'in the actual module, by torsion-freeness.')
s=s.replace(r'The proof of',r'The proof of')
v=Path('exploration/review-ordinary-blocks.tex').read_text()
v=r'''\subsection{The sizes of the individual terms}

In the same system there is also a description in the particular
basis of Proposition~\ref{prop:originalmodel}. Call an ordered
triple of nonconstant projected lines \emph{active} if the sum
in \eqref{eq:originaltable} has at least one term on a set of
positive upper triangular density. Say that a block is active
at position $i$ if its line belongs there to some active triple.

'''+v[v.index(r'\begin{theorem}'):]; v=v[:v.index('Use the group $H$ of pairs')]+r'''Use the same $H,K,M$ as in the proof of
Theorem~\ref{thm:ordminimal}. Recall the simultaneous alignment
of Corollary~\ref{cor:ordinarymixed}.
'''+v[v.index('Fix an active triple'):]
s+='\n'+v
Path('sections/homogeneous.tex').write_text(s)
s=Path('exploration/root-ordinaryconv.tex').read_text()
s=s.replace('by a function of\n$(r_1\\bmod J,r_2\\bmod J)$ for some admissible $J$.\nThe function may be taken finitely supported and bounded by',r'''by a function of
$(r_1\bmod J,r_2\bmod J)$ on a \emph{finite} quotient of $D$.
The function may be taken bounded by''')
s=s.replace(r'''slope restriction. We may decrease''',r'''slope restriction. We may decrease''')
s=s.replace('The class\nof approximants in the theorem is closed under finite sums\n'+'after intersecting admissible subgroups. Finite support can\nalways be restored to arbitrary accuracy by tightness, and\nradial truncation to the stated bound only improves the error.',r'''These approximants are closed under finite sums
after intersecting the subgroups. Radial truncation to the
stated bound can only improve the error.''')
s=s.replace('This proves the approximation.\n\nFinally',r'''This proves the approximation
on an admissible quotient. The subgroup obtained can be taken
of finite index in $D(S^c)$. Its quotient in $D$ is a direct
sum of a finite group with the free abelian group on $S$,
so a further finite quotient separates the elements of any
fixed finite list of cosets. By tightness, agreement on a
large enough finite list suffices. This proves the stated
approximation on finite quotients.

Finally''')
Path('sections/ordinaryconv.tex').write_text(s)
s=Path('main.tex').read_text().replace(r'\input{sections/actual}',r'''\input{sections/actual}
\input{sections/ordinary-linear}
\input{sections/ordinary-projective}
\input{sections/ordinary-transport}
\input{sections/ordinary-torsion}
\input{sections/homogeneous}
\input{sections/ordinaryconv}''')
Path('exploration/root-ord.tex').write_text(s)

