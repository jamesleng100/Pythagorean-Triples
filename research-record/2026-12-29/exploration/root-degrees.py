d=get('review-frob-degree.tex')
d=d[d.index('We use three elementary'):]
sub('A uniform bound on total degrees',r'We also use the following consequence',d[:d.index('% At the sign')].replace(r'\emph{Composition.}',r'\emph{Composition.}').replace('Let','Let'))
change('by the uniformity\nobservation.', 'by reversal.')
sub('of its indices. These have rank',r'The arrays $Z$ satisfy',r"""of its indices. Each $Z_v$ is determined by $U_v$ with bounded
total degree. Indeed on one axis take independent $u,w$. The pair
$(U(-u),U(u+w))$ determines $(U(w),U(u+w))$ with bounded degree
by addition. Each pair has $2r$ independent entries, so reversal
and composition show that $U(-u)$ is determined by $U(u),U(w)$
with bounded degree. Repeat with a third independent vector $w'$.
The two algebraic closures intersect in
$\operatorname{acl}(U(u))$ by the joint rank $3r$. Thus
$K(U(u),U(-u))$ and $K(U(w))$ are independent, hence linearly
disjoint over $K$. Descent gives the determination of $U(-u)$
by $U(u)$ with bounded degree. Apply this on each axis to
obtain the claim. In particular $Z_v$ has rank $r$.

""")
sub('determinations also have uniformly bounded total degree. Moreover',r'Fix $e=e_1$',r"""determinations also have uniformly bounded total degree.
Moreover for any positive integer $n$, on any two axes
$Z_{nu,v}$ and $Z_{u,nv}$ determine one another with bounded
total degree independently of $n$. The four additions of
Lemma~\ref{lem:transferaxes} give both determinations over
$K(Y)$ by composition. The pair of tuples is algebraic over
$K(Z_{u,v})$ by repeated integer additions, with no uniform
degree needed here. Thus the joint field of the pair is
independent of $K(Y)$ over $K$. Use linear disjointness and
descent to obtain both bounds over $K$.

""")
sub('again with bounded total degree. In reverse',r'This contradicts Lemma~\ref{lem:frobslopes}',r"""again with bounded total degree over $Z(p^b)$. To bound the
degree in reverse, first restrict the last determination to the
unsigned tuples $U$, using composition and the bounded
determination of each sign tuple by its unsigned one. Apply
reversal to the two length-$r$ tuples of rank $r$, then
recover the sign tuple again by composition. """)

