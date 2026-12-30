# Critical review of the intrinsic scalar theorems

I audited the actual main-paper files, including the three recent
examples, at SHA-256 prefixes intrinsic 28a75c72, splitting 3fac7f7d,
signed b3664e37 and convergence 69bd4b8c. The conclusions here
concern the claimed successive weighted limits. They do not imply
convergence on ordinary unweighted triangles, which §25 explicitly
warns can fail.

I did not find a new logical gap in §§38–41. I checked the interfaces
to the simultaneous representation, the type and block constructions,
torsion elimination, normalized transport and the two mixing
properties. The substantive upstream input is the weighted statement
about all matched lines. Matching of lines forced by a supposed bad
colouring alone would be insufficient. The actual statements in the
main paper have the needed quantifiers. The following are the
parts I particularly tried to break.

## Relative square

1. Both uses of the ergodic representation are legitimate. If
$M(X|B)$, the relatively independent square over $B$ has $M$ over
the diagonal copy of $B$, by the second assertion of the stability
lemma. The invariant field is then in that copy and $B$ is ergodic.
Moreover it has $M$ over the second coordinate. A finite sum of
products centred there is a sum of products with each first factor
centred over $B$. The correlations conditioned on the second
coordinate are the correlations over $B$ times bounded second
factors in both estimates. Finite partitions and centring preserve
the needed bounded approximation.

2. The starting system for the ergodic representation in
the converse-to-vanishing step is this relative square over the
whole second coordinate. The extra factor $X$ used for the
coefficient lemma is the first coordinate. Its conditional law
given $U$ is $\mu_b$ and the second state is $U$-measurable.
Consequently the multiplier $\overline{f(x')}$ is constant on
each fibre. There is no assumption that a joining sampled at
two different times coincides with the relative square.

3. A line occurring with positive conditional probability on a
positive set and with nonzero coefficient produces a positive
matching event by disintegration. The type is shared by both
labels under the matching isomorphisms, no matter which other
slot is chosen. The positive-type component theorem has no
restriction involving avoidance. The covering theorem allows
every two families of the common type, and their group is a
subgroup of a typical exact group for almost every component in
that type. The prime-order exclusions therefore suffice by
countability of the primes. In particular torsion-freeness is
available before applying the normalized frame lemma. Both
labels can be made fixed on a positive set by countability of
the rational group. The first assertion of the matching
proposition treats any two distinct slots and needs no
membership assumption on the third label.


4. The finite normalized orbit in that lemma belongs to the
new group. The old integrality condition need not be invariant
under $R(h)$ alone. The proof handles exactly this risk. With
$w'=R(h(n,u))^{-1}w$, transport takes $w'$ to $n^2w$.
Thus forward integer transport preserves the event $w\in M(u)$.
The skew product preserves probability since each fibre map is
a permutation. The event is therefore invariant modulo null sets
for all integers, then for all rationals. Although the restriction
may bias $u$, it does not bias the projected relative square,
whose law is ergodic. Pairing on the restriction integrates
squares of coefficient moduli since the restriction depends
only on $(u,w)$. The $w=v$ contribution is positive. The two
copies of the line over a common $u$ acquire the same scalar
under transport because they represent the same fibre line.
Their quotient therefore obeys the integer power identities
without choosing multiplicatively coherent representatives.

5. The solenoid formula uses all denominators since
$a/b=ab/b^2$. For $d\mid m$ one has
$T_{1/d}b=(T_{1/m}b)^{(m/d)^2}$, giving consistency and the
desired rational equivariance. The atom–dilation lemma is
valid even on a nonergodic system. Indeed for any invariant
finite measure on $L$, all the events $t(n^2)=0$ contain
$t(1)=0$ and have its measure. Their union is rationality at
$1$. Conversely the events $t(1/n^2)=0$ are contained in
$t(1)=0$ with the same measure, and their intersection means
$t=0$. This establishes irrationality at every nonzero rational
frequency off $0$ by rational automorphisms. Weyl then gives
Haar plus mass at zero. Equality in the nonatomic conditional
character test follows after forming the relatively independent
difference and applying the same argument. The uncountable
space of possible atoms is harmless because all threshold
supports are finite and only countably many positive rational
thresholds are needed.

6. The diagonal detection signs give $-1$ at the free slot after
division by its time. For an off-diagonal pair the slope term is
an orthogonal family indexed by the distinct positive ratios.
The Bessel estimate is uniform even when the set of ratios
changes. If $p_r$ are their probabilities on a fixed grid and
sector, the mean squared contribution is bounded by
$\sup_r p_r$ times the squared norm of the fixed test. Alternatively
one can use a fixed finite set of large Fourier coefficients and
the fact that each fixed ratio has vanishing probability. The
latter argument does not require an estimate on the largest
moving atom. The finite sets in the product algebra may overlap.
Sorting by multiplicity, or by the level sets of multiplicity,
recovers the product without treating equal points as distinct.
The invariant cardinality term is constant here by ergodicity.


7. The theorem does not need a proof that the linear kernel
span after integration over the second state is itself an
algebra. Orthogonality to the algebra it generates suffices.
Minimality of the factor follows from orthogonality to all
integrated kernels for bounded tests perpendicular to any other
sufficient factor. The spectral theorem on the relative square
applies to the square of the product conditional expectation,
since that is the integral of a product and its conjugate on
independently sampled states over exactly the same $b$.

## Splitting and affine realization

1. The proof uses $M_2$ over two different factors. The consequence
used repeatedly is valid for every probability extension $V$
of $B_0$, even nonergodic. In $X\times_{B_0} V$, average the
translates of $f(x)h(v)$ for $f$ centred over $B_0$. Expansion
of the norm squared and relative independence give the asserted
bound by the square root of the two-ratio conditional estimate.
This annihilates all invariant tests paired with a centred
product. There is no averaging of a varying or nonmeasurable
function of the ergodic component. One may in particular draw
a candidate label from an equivariant kernel on $V$ and keep
the enlarged $V$ independent of $X$ over $B_0$.

2. The first conditional support $A(x,u)$ is finite of fixed
size because the affine terms cancel on a pair of independent
draws given $x,u$. The mass at the realized value is invariant
on the ergodic $Y$ and is positive in expectation by the
homogeneous calculation. Sampling the independent candidate
$d$ with law $\omega_{u,u'}$ projects the invariant mass test
to that same law evaluated at $d$. Every atom consequently has
mass at least $n^{-2}$. This comparison only uses the independent
candidate, without conditioning $x$ on an atom event. The
strictly positive box integral follows because a nonzero Hilbert–
Schmidt operator has nonzero square $G^*G$, likewise Hilbert–
Schmidt. The homogeneous difference law converts that positive
quantity into atom collision probability, which implies positive
probability of an atomic pair of labels at a common original
point.

3. In the transitivity calculation, first fix $u,u',u''$,
all independent conditional on $b$. The unconditioned third
difference given that triple has precisely the required marginal
$\omega_{u,u''}$ after integrating $x$. One is allowed to remove
the null set for each possible sum of atoms of the two other
pairs before imposing that both links actually occur. No
conditioning on an event of measure zero is made. The missing
diagonal for a nonatomic distribution causes no problem
because all equivalence statements concern independent samples.


4. More explicitly, for a typical sample $s=(u,z)$ and the
conditional distribution $\lambda_x$, its neighbour indicator
has norm squared $p>0$ by ergodicity. By symmetry, transitivity
and Fubini, two independent samples have equal indicators if
related and orthogonal indicators if unrelated, almost surely.
Hence the mass of the realized indicator is $p$. This proves
uniformity on exactly $1/p$ indicators. A countable generating
algebra separates the finite measures with these indicators as
densities, providing the measurable codes. The common permutation
of class indices depends on $x$ and the time alone.

5. The comparison test $p_{x,u}=p_{x,u'}$ is invariant because
the two probability vectors transform under this same permutation.
It descends to $u,u'$ by the $M_2$ consequence with
$V=U\times_{B_0}U$. If the law of the sections over any typical
$b$ had more support points than the number of possible vectors,
independent samples of that many plus one distinct sections
would have positive probability. They would yield pairwise
distinct vectors at almost every $x$, a contradiction. Thus
the finite support assertion is justified without assuming
that an individual sampled section had positive mass beforehand.

6. There is a useful explicit absolute continuity check for the
restriction to the same section record and class. Write $s$
for the record, $r_b(s)$ for its conditional probability, and
$p_{x,s}(c)$ for the class probability vector. Relative to the
law of two independent samples $(u,z),(u',z')$ given $x$,
the new law in the cross-set comparison (including their possible
$z,z'$) has density
\[
 \frac{\mathbf1_{s(u)=s(u'),\, c(x,u,z)=c(x,u',z')}}
      {r_b(s(u))p_{x,s(u)}(c(x,u,z))}.
\]
It is enough to define this on positive denominators and set
it to zero elsewhere. Indeed one denominator accounts for
sampling the same record with its marginal probability and the
other for sampling the same class with its conditional probability.
Thus the almost sure relation is preserved and both finite
labels range over the whole selected sets. Inheritance of $M_2$
by $X_1|B_1$ uses the just established conditional independence
$X_1\perp U\mid B_1$ and the original $M_2(Y|U)$.

7. To pass from cross differences to differences within a set,
fix a typical $u'$ over the record of $u$ by Fubini. Subtracting
two cross differences with the same second label puts every
first difference in $D(u,u')-D(u,u')$. Only this inclusion
uses a fixed $u'$. Equivariance of the actual list $D_0(u)$
comes from the atom construction, so no equivariant Fubini
selection is required.


8. The membership test in $Z-A_1$ over an independent uniform
candidate of $D_0(u)$ is invariant. By $M_2(Y|U)$ every
candidate's membership descends to $U$. Hence different possible
$Z$ would translate the same nonempty finite subset of $L$ to
itself. A translation preserving such a set is torsion, and
$L$ is torsion-free. The final descent over $u,u'$ uses
$M_2(X_1|B_1)$ instead. Fixing a reference using a typical
external uniform random parameter produces measurable $G$ and
$\beta$ across all records. The translation of $G$ is a function
of each side separately in the relatively independent product,
so it depends only on the common record. The cocycle law follows
from composition on a simultaneous conull set.

9. The simultaneous version needs independence of the finite
joins. Individual independence of $X_1$ and $U$ would be
insufficient. The added sentence on finite records for joins
covers this issue. The realized finite label vector given $(x,u)$
has an invariant sorted list, constant by ergodicity of their
joint law as a factor of $Y$. The unsorted vector therefore
takes finitely many possible values. Applying the section
argument to that list supplies the conditional law of each
finite join given $U$. These laws are $B_\infty$-measurable.
The countably many coordinates and all records together give
$X_\infty\perp U\mid B_\infty$ by increasing conditional
expectations. Each finite stage, including finitely many
records over $B$, is still uniformly finite over $X$.

10. The affine product assertion concerns rational linear
combinations of the full $L$ coordinates. Even though the
character $e_1$ alone does not separate points of the solenoid,
a conditional coefficient of norm one here forces the
difference of the coordinates themselves to vanish. This uses
the homogeneous difference law on the ergodic relative square
over $U$. Its only alternatives are Haar and the point mass
at zero. Thus the quotient by the space of $U$-measurable
combinations genuinely gives Haar law for all characters
simultaneously. Conditional independence then reduces the
measurable combinations to $B_\infty$.

11. Each finite record over $B$ belongs to $\mathsf C(Y|B)$,
hence so does $B_\infty$. The law of $x'$ given that factor
is $\mu_b$ by applying preservation to $X'|B$. Since
$x'$ is known on $U$, conditional independence gives the
same law given $X_\infty$. This justifies the displayed
identity for each integrated kernel generator. The phenomenon
that a finite ordering extension itself projects ambiguously
onto $X$ does not affect that identity.


12. The step from a homogeneous coordinate to a finite stage
does require ergodicity of the full extension. It holds since
$X_\infty$ is a factor of the chosen $Y$. At any finite stage
the mass at the realized conditional value of the coordinate
is an invariant function, hence constant. The squared
conditional first-coefficient norm is exactly this mass by
the homogeneous difference calculation. It tends to one by
martingale convergence, and belongs to $\{0\}\cup\{1/k:k\ge1\}$.
Thus a stage with norm squared greater than $1/2$ already
determines that coordinate. No common stage for all the
coordinates is asserted.

## Affine removal and scalar tests

Stationarity here is the tower notion, stronger than invariance
of the law. It is closed under joinings by pullback, finite
extensions by taking the indicators of enumerated fibre points,
and invariant restrictions because every approximation estimate
survives bounded density change. A nonzero homogeneous coordinate
on a stationary system would restrict to a Haar coordinate on a
positive invariant event. The Haar coordinate satisfies $M_2$
over the trivial field by orthogonal characters and the largest
atom estimate for $r$, so preservation rules it out. This also
excludes two atoms in the conditional law of an affine phase
over any stationary joining. One first takes a simultaneous
positive threshold for their masses on a positive domain, then
adjoins an ordered pair of distinct such atoms by a uniformly
finite extension. The conditional nonatomic part contributes
nothing to its first coefficient by the homogeneous difference
calculation. With just one possible atom, the nonzero first
coefficient event is exactly the atomic event and hence invariant.

In the untwisting lemma one needs invariance under only one
extra independent shift. The overlap of the positive domain
with its inverse under a positive power exists by recurrence.
It stays invariant under the simultaneous action by commutation.
The cocycle identity is
\[
 \alpha(q,T_eu)-\alpha(e,T_qu)
                   =e^2\alpha(q,u)-q^2\alpha(e,u).
\]
Subtracting $\alpha(q,u)$ and adding $q^2\alpha(e,u)$ gives
the required $(e^2-1)\alpha(q,u)$. The quotient is well-defined
since $L$ is uniquely divisible. The two copies over the first
base coordinate should be taken in the original joining, not
in its potentially biased partial restriction. The proof does
so. The difference extended by zero is homogeneous and hence
vanishes, even if the overlap has small fibres. Its positive
sections suffice to descend the transfer to a positive
invariant domain. Ergodicity is needed only at the final step.


The calculation on a Haar fibre is valid conditionally on the
entire base array. It can be tested against products of bounded
base functions before integration in the starting Haar variable.
Nonzero surviving tuples solve the two coefficient identities
$v_1+v_3=v_2+v_3=0$, since each conflicting fixed ratio permits
only finitely many slopes. The remaining conditional coefficient
is governed by the affine atom test. Uniqueness of the transfer
over the stationary base gives rational linearity on $V_0$.
The corrected variables satisfy their Schur relation on every
actual triple. The joint law with the base then follows by
Fourier uniqueness on each finite character list.

For scalar tests in position $1$ the other two kernels have signs
$+,-$. In position $2$ they have signs $+,-$ as well, with the
weight on the final slot. In position $3$ they have signs $-,-$.
Dividing by the free time leaves a diagonal $e_{-1}$ in all
three. The weight replacement in the last two slots occurs
on the full extension and therefore remains valid on each of
the finite diagonal and off-diagonal terms, with fixed finite
constants. Equivalently their label marginals have exactly the
uniform extension law.

The kernel spans are self-adjoint algebras because independent
uniform choices over $X$ push under addition and conditioning on
a prescribed multiplicity to uniform choices over a new finite
equivariant set. Invariance gives constant conditional probability
of the multiplicity event over ergodic $X$. Restricting a
spectrally supported function to this positive invariant event
preserves its support since multiplication by that event commutes
with the representation. The same holds for all equivariant
conditional expectations and pullbacks. In particular it also
holds for weights on a nonergodic finite-choice extension.

The inclusion into $\mathcal Z_\square$ is obtained from the
relative inverse and detection before proving sufficiency.
The remaining coefficient of a projected function is tested
against $H e_{\pm1}(S)$ on the affine cover, with $H=1$ or
$H$ in the exact factor. Projecting onto $X$ gives precisely the
kernel divided by the size of its finite support, since the
conditional law of the true coordinate is uniform. The negative
sign just uses the reflected finite set. The projected weight
has the same spectral support by intertwining. This establishes
sufficiency without assuming that a finite label phase or its
transfer is already a function of the original system.


## Series, Ramsey lower bound, sharpness and lower bound on fibres

1. Projection of a colour partition on the affine cover yields
nonnegative functions whose sum is one before and after further
projection to the corrected fibre and exact base. The same kernel
can be used at every position because the law of a single
corrected fibre has the same product marginal with the base.
Orienting edges by the smaller vertex gives the same base at
the two last slots and an independent base at the first. The
two successive differences of independent Haar points are
independent Haar, including on a group with torsion. Thus each
triangle has exactly the displayed success probability. The
expectation lower bound uses only deterministic Ramsey after
sampling the finitely many colours.

2. The nontrivial exact-factor weights on a transitive set
are necessary. The subspace map from weights has norm multiplier
$\sqrt{k}$ because the product of two independent choices has
diagonal probability $1/k$. Distinct labels contribute zero
even after weighting by arbitrary products of exact-spectral
functions. Their homogeneous difference is Haar, the translates
along distinct ratios are orthogonal and the exact-factor
translates tend to the identity in the same weighted pair
average. The three-label expansion therefore has factor
$k^3/k^2=k$ on the common diagonal. Separately replacing the
three tests by bounded partial sums is legitimate while the
other two are fixed bounded functions. The sums of absolute
values converge by the three weighted Bessel inequalities.
The coefficient of the zero set is $a\|\mathbb E(1_E\mid
\mathcal F)\|_2^2\ge a^3$, accounting for the direction of the
deficit bound.

3. In the sharpness example the upper bound on nonzero
coefficients of an invariant lift follows from Parseval
and orbit size $m$. Applying it to the centred orbit sum gives
$k\le k^{3/2}/\sqrt m$, hence $k\ge m$. The $m$ points of
the displayed set are distinct already at the first character
almost surely, by a Haar circle evaluation on a nonzero field
element. The $m/2$ selected powers of a primitive $m$th root
of unity are rationally independent when $m$ is a power of two.
The induced torus coordinates are therefore independent uniform,
and the displayed normalized sum has exactly variance one.
The quantile CLT argument has uniform integrability by the
second moment. For at least two nonzero Fourier entries the
bound $2^s\binom ns\gg n^2$ is valid also when $s$ is near
$n$, since the minimum on $2\le s\le n$ is at an endpoint.
For one entry the local density estimate uses the integrable
fourth power of the single-variable characteristic function
and the strict inequality away from zero, giving the stated
uniform Fourier inversion. Thus there is no unaccounted family
of off-orbit coefficients of order $m^{-1/2}$.


4. In the lower bound example one may work at each typical
parameter separately. No measurable choice of representatives
splitting the phase group across parameters is needed. Evaluation
uses countably many chosen representatives after splitting the
circle subgroup by injectivity. The conditional sampling model
then follows from the exact matched expansion on bounded product
tests, by Fourier uniqueness and bounded approximation. If two
conditionally independent third states at the same parameter
differ downstairs, the first state is independent of those two
because $g,g+h$ are independent. The finite ambiguity of halving
then contradicts its nonatomic marginal. Thus every downstairs
coordinate is a function of its own parameter. The same proof
works permuting the slots.

5. For a fixed typical displacement $r$, the random displacement
sets of the first two parameters are independent and almost
surely intersect. Conditioning on one forces an intersection
value to have positive probability of membership in the other
for almost every successful draw. Exchanging the roles yields
membership in the two countable positive-probability lists.
Each set has at most one such value, since fixing both would
force the original coordinate into a finite set. Independence
therefore yields a common deterministic value. It is nonzero
for almost every displacement by integrating over $r$. Orienting
gives $[a(g+r)]=[A(g)+\Delta]$ and the analogous expressions.
The comparison in the cyclic variant works even for odd order
$m$. From
$[A+\Delta+\alpha B]=[A+\beta(B+\Delta)]$
independence and nonatomicity of $A,B$ force the multiplier
to be one and $\alpha=\beta=1$. Only the invertibility of
nonzero field elements and $\Delta\ne0$ are used. The final
application of the unshifted relation gives exact addition.
A nontrivial finite-coordinate character on the lifted points
cannot be constant, because each of the finitely many changed
signs or roots gives a Haar circle character upstairs. Exact
addition and pairwise independence then force character
expectation zero. All characters together give the product
Haar law and the stated conditional mass bound. This conclusion
is measurable on the original conditional marginal, independent
of the parameter-specific coordinate choices.


## Convergence, scalar square and minimality

1. The stronger choice of inner ultrafilters depending on every
outer tuple is explicitly allowed in the tower definition.
I traced the weighted estimates through the type and transport
arguments. Fixed-grid comparison precedes every outer average.
The projections onto compact-valued phases use continuous
majorants and the fixed character estimates. The list arguments
in the defect section use finite lists for a specified fixed
outer tuple before passing to larger cutoffs, not a common
inner ultrafilter across different outer tuples. The ergodic
component construction uses the same procedure on every
individual system, and never integrates its possible
nonmeasurable dependence on an ergodic component. Thus the
successive limsup extraction is appropriate. For $L$ real,
one can choose an unbounded sequence realizing a limsup.
For component measurability use integer $L$ and ordinary
successive limsups of the real and imaginary parts. Agreement
with the limiting value follows from the joint absolute-error
statement. The weights are probability weights for each fixed
admissible parameter tuple once $N$ is sufficiently large,
so all the reverse Fatou steps have fixed bounds.

2. Projecting the joint law on $A^2$ to the base $W=U^2$ gives
the actual weighted joining of $W$ by functoriality. Since $U$
is ergodic, almost every ergodic component of $W$ has both
marginals equal to the original $U$ law and is stationary as a
joining. The convergence theorem is available at this stage from
the signed series, before proving any mean-square characterization.
Integrating the component laws is justified on bounded product
tests by that convergence. Their invariance under a separate
shift of the first $W$ point passes to the integrated law.
This gives exactly the first application of the untwisting
lemma. It does not require the component measure to be preserved
by a separate shift of only one coordinate of $U^2$. The second
application takes place back on independent $U^2$ over a possibly
proper positive invariant domain. The recurrence argument applies
on the ambient product and the final ergodicity is that of $U$.

3. The joint projections onto the invariant and exact fields on
$U^2$ really disintegrate. For a fixed test the spectral measures
of each of its two projected pieces are integrals of the component
spectral measures by countably many Fourier identities.
Their disjoint Borel supports persist for almost every component.
This proves that the two pieces are the componentwise projections.
On the independent product the convolution formula then shows
vanishing of the invariant projection if the first test has
no spectral atoms, or vanishing of the exact projection if the
corresponding last test has zero mass on every exact coset.
In the latter argument only the Borel relation
$\xi\bar\zeta\in\mathscr F$ is integrated. No measurable quotient
of the dual by that subgroup is assumed.


4. The three scalar correcting phases in the detection proof
have the required signs. For position one the kernel in position
two carries the conjugate of an eigenfunction, so translation
contributes $\overline{\gamma(P_2/P_1)}$ and the positive scalar
cancels it. In the second and third positions the corresponding
conjugated weight contributes the reciprocal character to
arbitrarily small pair-law error. This uses the twisted pair
law on the finite extension, valid even when that system is
nonergodic. Sufficiency after projecting to the affine system
needs just bounded $H$ in the testing subspaces. This is a
dense class by the coset projection argument. The finite
trigonometric convolution preserves every coefficient
orthogonality and the bound on each projected function.
Errors in a single $L^1$ slot are uniformly bounded at all
times by the product of the other two supremum bounds.

5. Orthogonality of the resulting two scalar phases follows from
the weighted rotation law. Compact rotations needed for a
finite list are obtained by taking the closure of the tuple
of characters and using Haar. Their product test at the three
positions can be taken to have total character one. Its value
is zero in the limit unless the first character is trivial and
the second belongs to the exact subgroup. Agreement up to an
exact coset gives square error tending to zero by the pair law.
Bessel and phase approximation are therefore legitimate even if
the full formal indexing set is uncountable.

## Additional consequence

I prepared exploration/review-operator.tex as an optional
subsection following §41. It sharpens the qualitative minimal
factors to four exact operator norms when the two variable
bounded tests have $L^2$ norm at most one. It also gives the
explicit intrinsic series for every scalar phase coefficient,
hence every weighted mean square. The candidate lists obey
the same weighted Bessel bounds as the signed series. In
particular a positive value $b$ of any of these norms is
witnessed on a transitive set of size at most
$\|f\|_2^2/b^2$. At slot one in the mean-square case one must
group eigenvalues by exact coset. To attain the lower bound in
the supremum, take the two variable weights supported on a
small exact-factor event on which finitely many ratios of those
eigenfunctions are nearly constant. All proofs use only the
existing lemmas. The three-pass test build in
/tmp/review-1226/test-operator.pdf has 179 pages and no warnings.

