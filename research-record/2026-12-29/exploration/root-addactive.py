from pathlib import Path
def src(name):
 return Path('exploration/'+name).read_text()
p=Path('sections/actual.tex')
s=p.read_text()
if r'\label{sec:ordactive}' not in s:
 s=s[:s.index('The constants in that formula are retained')]+r'''The next argument shows that for this error one can discard
the phases of the constants completely.

'''
 q=src('ordinary-active.tex')
 q=q[q.index(r'\subsection'):].replace('any finite list of','any finite list of',1)
 q=q.replace('section of','section of')
 q=q.replace(r'By \eqref{eq:M1} partners',r'By \eqref{eq:M1} partners')
 p.write_text(s+q)
p=Path('sections/homogeneous.tex')
s=p.read_text()
s=s[:s.index(r'\begin{proof}',s.index(r'\label{thm:ordblocks}'))]+r'''\begin{proof}
Apply Lemma~\ref{lem:ordunique} and
Theorem~\ref{thm:ordactive} with one point as base.
For a fixed block the existence of an activity weight
strictly greater than zero is exactly positive upper
triangular density for some fixed pair of partner blocks.
Indeed the weights in this case are subsequential limits
of scalar probabilities. This gives all the assertions.
\end{proof}
'''
p.write_text(s)
p=Path('sections/sparsebase.tex')
s=p.read_text()
h=src('review-sparsecanonical.tex')
h=h[h.index(r'\subsection'):]
a=s.index(r'\subsection{A distinction')
s=s[:a]+r'''
\begin{corollary}\label{cor:countablepi}
There is one countable family of finite homomorphisms,
closed under products, which suffices in
\eqref{eq:sparseweak}, simultaneously for all tests.
Equivalently for almost every $c$ take the join of just
their fields on $X_c$, using this one family independent
of $c$. The scalar factor consists exactly of functions
measurable on that join on almost every component.
\end{corollary}

\begin{proof}
Choose a countable collection whose global spaces span a
dense subspace of the scalar factor by separability, and
close it under finite products. Along increasing successive
products the component projections converge to the projection
on the stated component join. Their integrated projections
also converge strongly, by dominated convergence. This
identifies the spaces as claimed.
\end{proof}

'''+h+'\n'+s[a:]
p.write_text(s)
p=Path('sections/intro.tex')
s=p.read_text().replace('to exact equations on those fibres at the sampled times.',r'''to exact equations on those fibres at the sampled times.
Theorem~\ref{thm:ordactive} identifies the least factor
for conditional mean square by the frequencies of occurrence
of these equations.''')
s=s.replace('ordinary scalar averages.\n'+r'\fi',r'''ordinary scalar averages.
Theorems~\ref{thm:localtests} and~\ref{thm:sparsebase}
distinguish the parts seen by local arithmetic tests and
by conditional averages over certain moving bases.
Theorem~\ref{thm:ordaffine} describes the ordinary factor
for trivial base by a connected compact group and a compact
group of affine symmetries.
\fi''')
p.write_text(s)
