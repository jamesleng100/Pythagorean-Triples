from pathlib import Path
r=Path('exploration')
f=(r/'root-frobinit.tex').read_text()
def sub(x,y):
 global f
 assert f.count(x)==1, (x,f.count(x))
 f=f.replace(x,y)
def block(x,z,y):
 global f
 a=f.index(x);b=f.index(z,a);f=f[:a]+y.strip()+'\n\n'+f[b:]
sub(r'''The differential of this incidence over fields of characteristic
$\ell$ forces multiplication by $\ell$ to lose information
through Frobenius. We combine this with a two-axis incidence
argument and two congruent primes supplied by multiplicativity.''',r'''Passing to differentials turns the integer indices into
coefficients in characteristic $\ell$. Multiplication of an
index by $\ell$ now forces a factorization through Frobenius.
Iterating produces a large inseparable degree. A separate incidence
argument lets us move a dilation from one axis to another. Applied
to two congruent primes, multiplicativity will force the same
degree to remain bounded.''')
sub('overfield, always including $k$. For nonzero vectors',r'''overfield, always including $k$. The rank of a tuple or a field
means its transcendence degree over $k$. Independence of fields
means additivity of these ranks. We use that over an algebraically
closed base, independent fields and also their algebraic closures
are linearly disjoint. Indeed for finitely generated subfields the
tensor product is a domain by geometric integrality
(\href{https://stacks.math.columbia.edu/tag/05P3}{Stacks Project,
Tag 05P3}), and the map to the compositum is injective by
dimension, using finitely generated subalgebras and localizing.
Pass to unions for general fields.

For nonzero vectors''')
sub(r'''with $A_u=\operatorname{acl}(Z_u)$. Assume that''',r'''with $A_u=\operatorname{acl}(Z_u)$. Assume the following.
''')
sub(r'''We give the elementary field details. For independent algebraically''',r'''We use three field calculations. For the first, an element
of degree at most $D$ over a field $F$ has $\ell^C$-th power
separable over $F$, by separating off the inseparable degree.

\smallskip\noindent\emph{Detecting separability by coefficients.}
For independent algebraically''')
sub(r'''irreducible over $A'H$ by independence over $A$.''',r'''irreducible over $A'H$, since $A'$ and $\operatorname{acl}(AH)$
are linearly disjoint over $A$.''')
sub(r'''inseparable over $PH$. Write each coefficient as a quotient of''',r'''inseparable over $PH$. Indeed adjoining purely inseparable
elements leaves every irreducible separable polynomial irreducible.
Conversely the minimal polynomials over $A'H$ are separable since
$A'H$ is perfect.
Write each coefficient as a quotient of''')
sub(r'''any nonzero relation'''.replace('any','Any'), r'''Any nonzero relation''')
sub(r'''We also use that for independent separably closed fields $P,Q$''',r'''\smallskip\noindent\emph{Intersecting fields.}
For independent separably closed fields $P,Q$''')
sub(r'''of the kind in \eqref{eq:adjustfrob} and algebraically closed $H$
independent of both jointly,''',r'''that are separable closures of finitely generated fields,
and an algebraically closed $H$ independent of both jointly, we use''')
block(r'''Indeed $P,Q$ are separable
closures''',r'''For any finite union $W$''',r'''To see this, choose separating transcendence bases
$\mathbf t,\mathbf z$ of the two finitely generated fields.
These are $\ell$-bases of $P,Q$, and their union is an
$\ell$-basis of $\operatorname{sc}(PQH)$. In fact the latter
is separable algebraic over $H(\mathbf t,\mathbf z)$, and the
differentials of the variables give a basis before and after
a separable algebraic extension
(\href{https://stacks.math.columbia.edu/tag/07P2}{Stacks Project,
Tag 07P2} for the $\ell$-basis criterion). Thus adjoining all
$\ell^j$-th roots of the entries of $\mathbf t,\mathbf z$ gives
degree $\ell^{j(|\mathbf t|+|\mathbf z|)}$. The two sets of
roots generate linearly disjoint extensions. Taking their unions
proves the intersection assertions, since perfecting a field
just adjoins all these roots of its own basis. For the second
assertion the same monomial bases over $P$ remain independent
over $\operatorname{sc}(PH)$.

\smallskip\noindent\emph{Construction of the fields $P_u$.}''')
sub(r'''It is contained in $B_u^{[-C]}$ by the degree bound.
Conversely it contains $B_u^{[C]}$, since $Z_u$ has degree at
most $D$ over $k(Z_{u+v},Z_v)$ and we can intersect with $A_u$
by the second formula above. Here that formula applies also
before the lower bound, since even one finite list has full rank.''',r'''It lies in $B_u^{[-C]}$ by the degree bound, since
$Z_{u+v}^{\ell^C}$ is separable over $k(Z_u,Z_v)$, so the
list criterion applies with $P=B_u^{[-C]}$. Conversely
take the separable closure $P$ of just one list. This already
has rank $r$, and $Z_{u+v}\in\operatorname{sc}(P A_v)$.
Now $Z_u$ has degree at most $D$ over $k(Z_{u+v},Z_v)$ by
subtraction. Hence
$Z_u^{\ell^C}\in A_u\cap\operatorname{sc}(P A_v)=P$,
giving the lower bound $B_u^{[C]}\subset P$.
All intermediate separably closed fields between the two bounds
are separable closures of finitely generated fields. Indeed
$B_u^{[-C]}/B_u^{[C]}$ is finite by the $\ell$-basis calculation,
so one can adjoin finitely many generators to the lower field.''')
sub(r'''Apply the list criterion for $A_{u+w},A_v$, enlarging the first
field to $\operatorname{acl}(A_uA_w)$. This gives
\eqref{eq:adjustfrob}, the sign equality following from symmetry.''',r'''Apply the list criterion for $A_{u+w},A_v$, enlarging the first
field to $\operatorname{acl}(A_uA_w)$ and using
$P=\operatorname{sc}(P_uP_w)$. Thus every list for $u+w$ outside
these finitely many exceptional planes lies in $P$. This gives
\eqref{eq:adjustfrob}. The sign equality follows by replacing
$(u,v)$ by $(-u,-v)$, since the condition determining a list
is unchanged when replacing $Z_{u+v}$ by $Z_{-u-v}$.

\smallskip\noindent\emph{Passing to differentials.}''')
sub(r'''case, since a common $\ell$-basis prevents any nontrivial
purely inseparable extension. In the second case
$P_{ja}\subset P_a^{[1]}$ by the kernel of the differential.''',r'''case. Indeed $P_a/P_{ja}$ is finite purely inseparable,
and full rank gives $P_{ja}P_a^\ell=P_a$ by the $\ell$-basis
criterion. Iterating gives equality of the fields. In the
second case $P_{ja}\subset P_a^{[1]}$ by the kernel of the
differential
(\href{https://stacks.math.columbia.edu/tag/031W}{Stacks Project,
Tag 031W}). Here the differentials of an $\ell$-basis of
$P_a$ stay independent in $S$ by the same disjoint-bases
calculation.''')
sub(r'''Extend $u,v$ to respective rational bases of three-spaces,''',r'''Take $u,v$ nonzero and extend them to bases over $\mathbb Q$
using integral vectors,''')
sub(r'''These are orthogonal pairs. Up to signs the successive additions
go through $(s,v),(s,t),(u,t)$, as required.''',r'''These are orthogonal pairs for the displayed form. Subtract
the first in the first axis from $(nu,v)$ to reach $(s,v)$.
Using the second, then the third, then the fourth, reach
$(s,t)$, $(u,t)$ and $(u,nv)$ in turn, allowing signs as in
the hypotheses.''')
sub(r'''Choose dual bases $a_i,b_i$ starting with $u,v$.''',r'''Choose dual bases $a_i,b_i$ starting with $u,v$, possible
since their pairing is one.''')
block('Otherwise take a\nfurther ultraproduct where the required degree',r'''Fix $e=e_1$''',r'''Indeed over $K(Y)$ use the four additions of
Lemma~\ref{lem:transferaxes}, with the uniform total degree
bound for each addition of $Z$-tuples and the composition rule.
Both endpoint tuples are interalgebraic with $Z_{u,v}$, hence
their joint field is linearly disjoint from $K(Y)$ over $K$.
To descend a determining polynomial, expand its coefficients
in a $K$-basis of $K(Y)$. Each component still vanishes at the
given tuples by linear disjointness, and some component stays
nonzero as a polynomial in the output after evaluating the
inputs. The same degree bound therefore works over $K$.''')
sub(r'''The arrays $Z$ satisfy both field lemmas, with a common degree
bound $D$.''',r'''The arrays $Z$ satisfy both field lemmas, with a common degree
bound $D$. In fact each sign variant of a sum is obtained
by adding the two correspondingly signed inputs. Hence the
determinations also have uniformly bounded total degree.''')
(r/'root-frobenius.tex').write_text(f)
base=Path('finite-colours.tex').read_text()
x=base.index(r'\section{Algebraic relations for multiplicative functions')
y=base.index(r'\section{Conclusion}',x)
(r/'root-finite-frobenius.tex').write_text(base[:x]+f.strip()+'\n\n'+base[y:])

