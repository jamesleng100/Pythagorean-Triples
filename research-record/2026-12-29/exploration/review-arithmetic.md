# Independent stress test of the arithmetic, finite-colours.tex

This is a second reading of top-level finite-colours.tex at SHA-256
d860b0195b6835a70a7fb816579d757455d4b5de87a4a9e1295837676a5df679.
Line numbers refer to this version. I am checking for logical defects,
including failures of quantifier order, circular uses and hidden
uniformity assumptions. The status is an audit of a research draft,
not a formal verification or a claim of priority.

## §§11–12, the derivative argument

* At 2192–2209, [Frantzikinakis–Host, Theorem 1.1](https://arxiv.org/pdf/1403.0945#page=2)
uses precisely $U^s(\mathbb Z/N\mathbb Z)$, for every sufficiently large
integer and all bounded multiplicative functions, with $Q,R$ depending
only on $s,\epsilon$. It suffices to fix $s=d-1$ and choose the
ambient modulus to be a prime comparable with the box size. The
structured summands are bounded by one, and each successive difference
thus has every other test bounded by one. To absorb one frequency of
the box, choose two other forms. Their reductions remain independent
for large primes. The coefficient of the varying weighted term is
therefore controlled by the norm of that single difference. A fixed
congruence weight also causes no problem. On the entire prime cyclic
box the additive frequency may first be rounded to a cyclic frequency.
The remaining bounded frequency has a possible seam at the extreme
residues. Clipping by the polygon leaves the seam away from the
support for a sufficiently large ambient modulus.
* For the rare-value integral there is no measurability requirement
on decompositions chosen separately for each frequency. The cells
have fixed endpoints chosen according to the common $Q,R$. The
pointwise upper bound is a sum of absolute values with just the
designated character present. For an exact coset the projected
character is Haar since the subgroup meets the indicated coordinate
axis only at zero. The approximate argument uses the squared sinc
density on the line or its discrete version on the circle, with
Fourier transform a triangle. Thus the second integration counts
pairs with difference of size at most $2R$, as required even when
$R$ depends on the data or $N$.
* At 2277–2323 the designated slot is the only slot used for interval
sums. Its modulus may depend on approximations already made in other
slots, because the error bound for those slots is uniform in any
bounded designated test. On fixed residue classes a free variable
in a slice transforms intervals into arithmetic progressions in the
designated form, with step the modulus times its fixed coefficient.
The replacement property follows from the stated interval hypothesis.
For the sum of $|h(n)|$ insert $\log n$ and expand using exact prime
powers. For terms $n=mp^j$ with $p\nmid m$ one can bound
$|h(n)|\le 2|h(m)|$ before dropping the coprimality cutoff. This gives
$O(N\sum |h(m)|/m)$ by the prime number theorem. The displayed Euler
product bound is $\exp(O(\sqrt{\log\log N}))=o(\log N)$, so the
argument indeed gives $o(N)$ including the elementary small-$n$
tail. In proofs where fewer than three original forms occur the
dummy tests can always be taken constant on the ambient prime field,
with no sign restriction on their forms.
* For 2339–2395, [Balog–Granville–Soundararajan, Theorem 2.1](https://dms.umontreal.ca/~andrew/PDF/MultAPs.pdf#page=8)
has an absolute implicit constant and a freely chosen $T\ge 1$.
The term $1/\sqrt T$ allows $T$ fixed from the mass lower bound.
Gaussian integration gives a positive-measure set of good parameters
uniformly on the proposed subsequence. For a subset of a unit
interval of measure $\delta$ the set of translations giving positive
overlap has measure at least $\delta$ by integration against its
autocorrelation. It is open, symmetric and contained in $[-1,1]$.
The shortest-path proof still works after requiring the path to
stay inside this interval, because any point of overlap in that
interval supplies an admissible shortcut. Thus the exponent bound
extends uniformly. The two-addend defect outside the unit interval
follows explicitly by using
$\tau(x)=\tau(1)+\tau(x-1)+O(1/\log N)$ and
$\tau(x+y-1)=\tau(x-1)+\tau(y)+O(1/\log N)$ in the carry case.
Dyadic homogenization yields a locally bounded additive real
function, hence a linear one. For a fixed circle homomorphism,
comparison of two frequencies with a large limiting coefficient may
use powers of the two characters after the limit. No uniform power
bound is needed for that uniqueness argument.
* At 2424–2509 a surviving annulus implies concentration on a common
real scale of $u/R$ at one slot. The Archimedean removal works at
all fixed Fourier parameters needed for the finite-dimensional
coefficient vector. Smooth compactly supported tests have integrable
Fourier transform. Compactifying the coefficient space is legitimate
because after restriction to an interior polygon the annulus event
lies in a uniformly bounded part and the evaluation is continuous.
For a fixed limiting coefficient vector, a direction transverse to
all forms and almost every parallel line make the logarithmic
expression analytic and its $(d+1)$st derivative a rational function,
where $d$ is the common degree. The roots of the linear forms on
the chosen line are distinct. At each root the first nonzero
coefficient in the Taylor series of the corresponding polynomial
forces a genuine pole, even if that coefficient vanishes to positive
order at the root. This prevents the limiting identity. In the
bounded nonzero integer-defect scale the torus-valued calculation
only determines a countable list of possible lifts at each fixed
torus parameter. The same analytic argument applies to every lift
whose resulting polynomial is nonzero. At scales tending to zero
the finite image on a set of large probability needs no fixed
choice of lift of $B_N$. The number of possible coefficient vectors
in a bounded ball is uniformly bounded once their residues are.
* At 2512–2566 the partition of the conditional distribution of
$\rho$ is possible because a largest atom bounded below would
contradict the annulus estimate with a moving inner radius. Each
point changes from light to heavy in at most one interval.
Dominating any two distinct linear forms by independent inputs is
valid by injectivity of the integer linear map. Thus the cost of
two changes in a retained interval is at most a constant times the
sum of the squares of its movement probabilities, independently
of their number. One fixes the number of intervals first and the
light threshold second. All choices of centres are made only
after that step. The projection on the exceptional remaining
slot cannot erase the polynomial because $|H_j(x)|\ge c_0$. In
particular, from $Q=Q^\perp+tH_j$ one obtains
$\rho\le C\|Q^\perp\|+C\epsilon_N\rho$. This also covers a
one-dimensional coefficient space in which the right-hand
projection is zero.
* At 2585–2657 the two rotations are selected from one fixed finite
set of arbitrarily large reciprocal norm sum. The density, not
an independence assumption on solutions, suffices by the variance
bound on the whole triangle. Triangle preimages are all inside
the stated box for these odd prime norms. No angular difference
multiple of $\pi/4$ is possible since that would give the prime
norm ratio the form of a square or twice a square in the rationals.
Consequently the three trigonometric functions have rank three.
Subtracting the logarithmic terms from all three entries at each
rotation preserves the diameter. The common normalized hypotenuse
is within $\epsilon_N\Delta_\gamma$ of a convex combination of
the other entries. Their total diameter is at most the distance
between the two endpoints plus this error. This is what supplies
a *relative* smallness estimate for the new polynomial.
* In §12 no limiting uniformity in the number of levels is required.
For each fixed finite triangle there are only finitely many
constraints on how small the parameter $t_N$ must be. A rational
linear embedding of each countable span retains each leading
difference. In the local-ring application include the finitely
many prime images up to $2N^2$ and their inverses before localizing
at the contraction. Every permitted denominator remains a unit
in the original ring. Krull intersection is used only on that
Noetherian local subring. In the nilpotent quotient the logarithm
of principal units is an additive-group homomorphism into a
divisible group and can be extended to all units. The proof uses
the logarithm of a ratio with equal residues, exactly the subgroup
on which the extension is prescribed.

## §13, the principal-unit theorem

* The abelian-dual version of the short-path argument applies to
the open subgroup generated by the overlap set. In the first
alternative of the finite-atom lemma a measurable exponent can be
chosen by taking the leftmost admissible value in a compact
interval. The uniform prime sum formula follows by partial summation
with the classical error in the prime number theorem and a change
of variable to $\log p$. It holds also for $s\to0$ uniformly on
bounded intervals. Haar averaging over the open subgroup eliminates
the exponent and bounds the sum of exceptions outside its finite
annihilator.
* For the filtration comparison at 2881–2948 one has Fourier control
of every coset by Haar inversion, including arbitrarily deep prefix
cosets. Marking the heavy prefixes and partitioning according to
the distribution of the first light levels incurs a number of
comparisons depending only on the two chosen tolerances. In each
nonsingleton interval the other end-prefixes leave at most one
possible prefix for the lone changing slot. At a singleton the
affine constraint after conditioning on the heavy parents is
one coset, with boundedly many exclusions. For fixed values of
all other labels, any permitted end-prefixes from different
intervals are consistent by nesting and uniqueness. Thus at most
one interval is counted for a given proposed first-changing
slot. This detail prevents the light-slot cost from depending
on the filtration length.
* At 2957–3091 the structural split is only on a subsequence, and
bounds on the finite profile may depend on the initial atom bound.
For a failing cancellation sequence fix the restriction of the
character to the finite subgroup. A large interval sum on a
residue class gives an initial sum after dividing by the gcd
and applying Dirichlet character orthogonality, of length
comparable with $N$. Halász gives the fixed character with
bounded exponent. Raising the finite characters to a common
power and applying the prime sum formula makes this exponent
$O(1/\log N)$. The discrepancy sets at the principal and at the
unstructured frequencies differ only by sets of bounded
reciprocal prime sum. Removing lifts of the fixed sparse tail
therefore preserves the cancellation. Conditional comparison
with a product law is made after prescribing bounded valuations
and unit residues at a fixed finite number of primes, a bounded
list of fixed positive-density congruence conditions. Only then
is the tree comparison applied. In particular it never uses a
product assertion for the full correlated local profile.
* The uniformity recovered at 3141–3340 depends only on the
probability, the characteristic and the forms. One may choose
a representative in $1+I$ whenever writing a polynomial in an
element of a faithful orbit image. The image is faithful on all
listed vectors, so an element killing every vector after
subtraction of one represents the identity there. Independent
uniform lifts of the separate noises absorb all the other choices
of section, even after arbitrary lifts of local cyclic factors.
On conditioning a prime calculation on a set of measure bounded
below, each largest atom increases by at most the reciprocal of
that lower bound. For the varying large-prime cyclic image, the
rational function of the projective coordinate has degree at
most two and is nonconstant off finitely many bad primes. For
$p=\ell$ the analogous rational function on the local field has
no atoms. The unit-part projection and passage to the procyclic
coordinate lose only countably many choices. A nonatomic law on
the compact procyclic group has maximum mass on its level-$b$
residue classes tending to zero by compactness. Thus all
permutation sums are distinct modulo a sufficiently large fixed
$\ell^b$ on some choice of samples. This proves nonvanishing of
the determinant polynomial even in characteristic two. Its
factor nonzero at one acts by a unit, so the power
$(g-1)^{\ell^b}$ kills every listed vector, a contradiction.
* The combined unit group argument uses boundedly many primes
tending to infinity. The selected size is controlled because an
enlargement by a genuinely new generator at least doubles the
order. In the joint local character test a nontrivial character
of the image is nonprincipal on $\mathbb F_p^\times$. Its sums
on any interval in a fixed residue class up to a fixed multiple
of $p$ are $O(\sqrt p\log p)$ by the prime Gauss sum and the
Fourier expansion of a progression. The omitted multiples of
$p$ are boundedly many. Hence the comparison is uniform,
including under any fixed choices of signs on the finitely many
input polygons. The bounded total-variation error follows by
Fourier inversion on a bounded group.
* The valuation argument needs no independence of the unit
terms from the valuations. One removes the bounded list of
possible unit labels by taking a union of events, after fixing
the independent noise. Splitting off the fair choices at any
finite set of large primes is possible since the two required
profiles have probabilities $1-O(1/p)$ and $1/p+O(1/p^2)$.
The resulting character bound holds for every finite set, with
the same mass and subgroup-order bounds. Exhaust all primes
within one model, using a subsequence in its finite orbit group
in positive characteristic or its trivial finite subgroup in
characteristic zero. The summability of the exceptional prime
values gives positive probability of vanishing valuations there,
except for the finitely many small primes whose valuations can
be chosen individually.
* At 3342–3418 the orbit images are quotients by stabilizers in
the appropriate module reduction. A principal unit fixing a
vector at the preceding level contributes $(g-1)w_i$ at the
next level. Products of two such increments have the extra
factor in $I$ needed for additivity. Invertibility of each
coefficient makes every individual orbit value determined by
the other seven. The universal improved atom bound transfers
back to the polygon by one-dimensional character inversion
and then to $[2N]$ by the fibre bound for a fixed linear
form. This gives a uniform barrier against atom loss over
arbitrarily many levels. At a first crossing, either the new
atom tends to zero along a subsequence, contradicting the
rare-value lemma on the one-step affine coset, or it stays
bounded below on a subsequence, contradicting the improved
bound. Krull intersection has been applied only after passing
to a finitely generated submodule over a Noetherian local
subring. If both leg vectors vanish the original assertion
is trivial and no zero-ring localization is needed.

## §14, local and global lifting

* At 3438–3461 boundedness under all rational linear functionals
is combined with finite image modulo the additive defect group.
The latter step uses the scalar law under integration over a
compact dual. The convergence is the successive limsup bound
of §3, so repeated reverse Fatou applies before any ultralimits.
The range is contained in a finitely generated subgroup of a
rational vector space, and its finitely many group-basis
coordinates are bounded by their extensions to rational
functionals. For the equation with square coefficients there
are only finitely many choices of the errors converting ratios
to differences of values on the three polynomial times.
* The weighted homogeneous lemma uses the actual independent
$q_1,q_2$ choices. An orbit homomorphism concentrated on a
finite subgroup away from a summable set of primes has, on
either ratio, the corresponding $q_i$ label up to a fixed
finite orbit subgroup with vanishing error. This follows by
counting divisors as in §2, with the $L$-dependent sector weight
fixed at the inner vanishing step. Infinite orbit at the first
slot prevents an atom by either a prime of infinite order or
finite subgroups of unbounded size on fixed lists of primes.
* The cocycle extension over the augmentation localization at
3498–3528 is valid for each subgroup separately. The group
algebra is free over the subgroup algebra, so tensoring carries
its augmentation ideal injectively into the whole algebra.
Localization is flat. The graphs of the two cocycle maps have
disjoint domain summands, hence impose no new relation in the
original module alone. After dividing by the annihilator,
the quotient action is genuinely given by scalars, and every
group ring element of nonzero augmentation is a local unit
there. Thus the construction applies even if the original
principal-unit lifts of quotient elements are only specified
as actions.
* The characteristic-zero module argument first establishes finite
generation of $C$ via the homogeneous case on the enlarged
module. Only after that step does it use Nakayama on $C$.
In the square-coefficient case the equation modulo the defect
ideal becomes the homogeneous relation of §12 after multiplying
by $P_3^2g(P_3)$. Equal residues follow from infinitely many
slopes. The monic extensions for rational powers are flat,
and localizing at the residue-one lift gives a faithfully flat
extension. The inductive parameter is the rational rank of
the subgroup of defects, which decreases because the enlarged
defect correction group lies in the rational span of the old
one before taking the nonzero linear functional's kernel.
* In characteristic $\ell$ the constant in the moving quotient
lemma is independent of the depth $n$, since it is applied to
the original map $g$ and its quotients, after all the finite
corrections have been restored. The argument uses the positive
frequency of the original relation, not a frequency after fixing
corrections that could shrink with $n$. The identity
$B_{n+1}\cap\Gamma_2=(B_n\cap\Gamma_2)^\ell$ eventually follows
from the bounded exponent of the $\ell$-primary torsion in the
finitely generated quotient $B/(B\cap\Gamma_2)$. This is enough
to force stabilization at $J$ in the torsion case and permits
Nakayama on a finitely generated stabilized $C_n$. No global
separation of the module by powers of the maximal ideal is
used. Inseparable monic root extensions remain flat. The
linear functional on the enlarged group is well defined by
powering into the old group and dividing in $\mathbb Q$.
* The global argument at 3804–3940 localizes a finitely generated
module over a potentially non-Noetherian abelian group algebra.
Joint separation by maximal localizations only needs the
annihilator of each nonzero element to be proper. If $v_1$
has zero residue but the localized module is nonzero, the
other two reductions are nonzero and proportional, and
Nakayama gives a cyclic module. For $b\ne0$ the group law
$1+(b)\to(b)/\mathfrak m(b)$ is additive after subtracting
one since $(b)^2\subseteq\mathfrak m(b)$. Its extension to
the units through a divisible group is legitimate, and the
moving-list lemma is applied twice in the indicated order.
For the global finite-image conclusion use only finite
products at first. The atom bounds are uniform in all finite
products by the original positive weighted frequency. An
arbitrary finite number of distinct global images can be
separated in a finite subproduct. This avoids any infinite
intersection of weighted full-measure events. The normalized
product has the same stabilizer for all three vectors because
their localized values are unit multiples of each other.
The final exact scalar interpolation and the no-atom hypothesis
remove the ordinary components without requiring the second
orbit on the ordinary product to have finite image.

## §17, positive characteristic

* The reduction in 4853–4894 uses only the positive-set rotation
argument. Clearing the denominators of a rational right inverse
costs one fixed integer dilation, preserving the scalar relation
because its dilation multiplier is a unit even in characteristic
two. The five free integral kernel directions give genuinely
distinct tuples, and each omitted coordinate remains absent even
in the criterion for an integral argument.
* In 4899–4942 boundedness of total degree and tuple length
gives a bounded number of coefficients. In the third observation
include these coefficients among the data before taking the
ultraproduct. Algebraicity then gives a polynomial over the fixed
prime field in the recorded data. Fixed degree and finite
coefficient field yield a finite list, which is exactly the
pigeonholing input later. The other two compactness arguments
only need a witness over the varying base, obtained by clearing
the finitely many denominators.
* [Furstenberg–Katznelson, Theorem B](https://doi.org/10.1007/BF02790016)
is also stated as [Tao–Ziegler, Theorem 1.2](https://arxiv.org/pdf/1306.2886#page=1)
in the requisite finite form for arbitrary integral vectors and
a positive integer dilation. In 4946–4972 the density available
on copies of $[M]^m$ is independent of $M$, since the count over
shifts in the surrounding box is exactly $M^m|E_N|$. A recovered
pair of starting point and step corresponds to at most $M^{m+1}$
choices by fixing its local initial point and local dilation.
The iterative use of this argument gives positive density for all
the new shift variables simultaneously.
* The first minimality excludes an empty face by freezing its
omitted variable, and the second minimality keeps only the length
of the last face under control. A dependence among the $r$
calibrating outputs over lower functions can be assumed to use
a minimal number of outputs. If, as a polynomial in one output,
it vanished identically after substitution of the others, at
least one of the boundedly many coefficients gives a dependence
on fewer outputs on a dense subfamily. Otherwise freeze every
other last coordinate and the extra parameters. Each previously
lower function still misses some coordinate of $X$, and the
other outputs are now at most $r-1$ functions of $X$ alone.
This contradicts the second minimality. The generic-sample
argument for the $F$-tuple needs only that membership of a set
in the ultrafilter implies positive relative density along a
subsequence. Excluding every $o(1)$-density family guarantees
this property, including for the possibly uncountable class of
lower functions.
* In the additional probes at 5084–5109 imposing all the
$(j,k)$ shifts keeps the whole common list $G_i$ unchanged
at $k=j$. After choosing which output is determined, the
recentering map is invertible on all variables because one
original increment was zero. In particular the additional
positions are now absolute variables, not differences from
a moving centre. Membership of the recentered tuple in the
previous family preserves every earlier probe assertion.
* The two primes can both be arbitrarily large without any
claim about their quotient. The number of divisors in the
fixed prime list concentrates on the whole surrounding box, so
a positive-density subset retains enough incidence count
even if its starting density is very small. The preimage
intersection and all subsequent density lower bounds may
depend on the selected primes. The needed degree bounds do
not. Every finite list of the shifts in (genericface) follows
from the grid lemma because the vector $H$ is a multiple of
$pq$. This gives the ultrafilter by the finite intersection
property, with no countable-intersection claim about density.
* In 5196–5232 the coordinate changes have fixed nonzero
determinant on the free variables. Their image is dense
in the stipulated sense in a fixed enlarged box, since the
indices are fixed before the ultraproduct. The key point
in the triple-independence test is freezing the other two
new axis values only after changing all three coordinates
of that axis. Any function missing the whole original axis
still misses the one surviving coordinate. The other two
tuples can themselves be used as lower functions. The
remaining $z'_j$ are free throughout, as required to invoke
the calibration lemma for $F$.
* At 5242–5285 the output requiring the sum of shifts
equals the output at the first shift with the last
coordinate translated by the second shift. The shared list
has been removed. At additional positions the identity uses
$z+a-x_i$, and the original $x_i$ is an unshifted base
variable. Thus this argument misses every $h_k$ exactly as
needed. The witnesses work for proportional indices as well.
Simultaneously dilating by either prime uses only a linear
comparison of output tuples, with coefficient in $K^\times$.
* At 5327–5368 the rank formula first uses an auxiliary
direction and the algebraic-closure intersection over the
line to handle negative indices, then ordinary addition and
clearing denominators. The diagram of
[Bays–Breuillard, Theorem 3.3](https://arxiv.org/pdf/1806.03422#page=18)
can be assigned $a,b,x,c,y,w,z$ at indices
$1,2,3,12,13,23,123$, respectively, where a subscript denotes
the sum of the corresponding basis vectors. This gives the
six required lines and exceptional triple $w,c,y$. Their
§3.0.1 permits arbitrary algebraically closed fields. The
general stable-theory source, [Bays–Hils–Moosa, Theorem C.2](https://arxiv.org/pdf/1502.06521#page=30),
has the same exception. Only the first three group elements
are used from the Bays–Breuillard version.
* To recover the third direction, $Z$ is independent of
$(W,V)$, and $A+B$ is algebraic over $W,V$. The automorphism
sending $Z$ to its independent copy can be taken over the
algebraic closure of these parameters. After adjoining
$Z'$ to the base, $A'$ has rank $r$ because $(A',Z')$ is
the automorphic image of $(A,Z)$. Its interalgebraicity with
$W$ now shows that it is independent of $A$, so $C=A'-A$ has
the required rank. All field degrees before independent
base extension are preserved, including inseparable degrees.
For independent fields over an algebraically closed base,
linear disjointness follows first for finitely generated
subfields by geometric integrality and the full dimension
of their joint generic point, then in general by finite
character.
* In 5411–5428 write $P_n=ne_1+e_2$, $Q_n=P_n-e_3$ and
$D=e_1+e_3$. The two moves $P_n\leftrightarrow Q_n$ and
$Q_n\leftrightarrow P_{n+1}$ use the plane containing the
two indices and the line difference $e_3$ or $D$, respectively,
intersected with the fixed target plane. Neither difference
lies in either target plane. Each candidate has rank $r$
because the coefficient of the independent second generic
is one. Thus all moves in both directions are legitimate,
including when the index is divisible by $\ell$.
* The auxiliary field $L$ at 5432–5451 is independent of the
two pairs separately. Over it $B$ and $nA$ differ by a
constant, hence generate the same field without even a
purely inseparable discrepancy. The two degree factors for
the remaining comparison are at most $D^r$ by actual
specializable witnesses in the respective directions.
The sole uncontrolled group-coordinate index is the same
for every $n$, so cancels. The algebraic group decomposition
uses [Milne, Theorem 8.27](https://www.jmilne.org/math/Books/iAG2022.pdf#page=165)
over a perfect field and [Corollary 16.15](https://www.jmilne.org/math/Books/iAG2022.pdf#page=340)
on the connected affine subgroup. The unipotent part is killed
by a fixed $\ell$-power, while every multiplication map has
zero-dimensional kernel by the preceding rank argument.
For primes outside the characteristic the count on the
abelian quotient follows from [Milne, Abelian Varieties, Theorem 7.2](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=39).
Each quotient kernel point has exactly $p^t$ lifts to the
group kernel. The differential is invertible, so the generic
degree equals this kernel cardinality. With the direction
of $R_k$ as defined, $R_k(qA,pA)=(p/q)^{2r-t}$.
All $b$ axes contribute positive $p$-valuation, impossible
under the bounded simultaneous comparison.

## Independent check of the proposed classical replacement

I also checked the 219-line version of exploration/slopes-fields.tex
against [Edixhoven–Romagny, Definition 2.1 and Theorem 2.11](https://imag.umontpellier.fr/~romagny/articles/artin_birational_law.pdf#page=4).

* For the field intersection, the joint locus over the large fixed
field projects onto a constructible dense subset of the locus of
the auxiliary tuple. This last locus descends to the algebraically
closed ground field by independence. Its ground-field points are
Zariski dense even after extending constants, by expanding
coefficients in a ground-field basis. Simultaneous specialization
therefore leaves all the required denominators nonzero. The
compositum of the two perfect fields remains perfect, so the
Galois disjointness conclusion follows from the intersection.
* When extending the Galois element fixing two other planes,
one may explicitly extend the resulting compositum automorphism
to the ambient algebraic closure before using $A_{u,w}$. The
fixed-field argument then places the coefficients of the finite
orbit polynomial in $P_u$. For $P_u\subset P_vP_s$, the second
extension fixing $A_{v-w,s}$ uses independence over $A_{v-w}$,
an algebraically closed field. Localization of the indicated
tensor-product identity gives precisely the two disjointness
and intersection statements used later.
* The generic constant identifications are rationally invertible
over the extended constants because the two-point composita agree.
The identification sends $x_j*c_k$ to
$(x_j*c_k)*c_i=x_j*c_{ik}$, giving the same shared second
input in the comparison of the two operations. With the three
orientations agreeing up to reversal, symmetry follows.
* In the finite coefficient construction the system of equations
is an intersection of kernels in a finite-dimensional coefficient
space, so a finite subsystem gives the same solution space. A
solution with all denominator coordinates zero would force all
numerator coordinates zero by density and independence. The
reverse specialization argument expands the finite numerator
and denominator coefficients in a common basis, which stays
independent after adjoining the independent input field. This
also applies when the first field is itself a compositum.
* The degrees of two successive generic translations multiply
because $z$ is independent of $(x,y)$ and $y$ is independent
of $(x+y,z)$. Conversely $z$ is independent of $(x,y+z)$,
so comparison with the single translation gives $d^2=d$
including inseparable degrees. The three birational pair
projections restrict to open immersions on a common dense
open of the graph. The pair images have nonempty open sections
for every point after shrinking the common base to the
intersection of the six open coordinate projections. Each
fixed-coordinate section identifies the other two open
sections, preserving their density after the remaining
restrictions. The generic associativity identity holds on the
whole joint domain by separatedness. The dense irreducible
open chart gives connectedness of the resulting finite-type
group, and symmetry on the dense domain gives commutativity.

I found no logical obstruction in the above sections or the
classical alternative. The two optional clarifications on
ambient field extension and generic constant identification
were sent to the author of the replacement.

## §15, transport over a general base

The time variable matters in this section. Here are my checks.

* The no-atom assertion for any fixed nonzero vector $v$ follows
after clearing its denominator and using (M1), because the possible
lifts on fibres differ by finitely many errors and $K$ has finite
orbits. If $\gamma(r)Kv=Kw$ then $h(r,u)v$ takes at most
$|E|\,|Kv|$ values. This uses normality to transfer a coset
correction to the left. The integrated collision probability for
two independent choices of $r$ is exactly the (M2) expression
for $F_v,\overline{F_v}$. Hence the bound is uniform in the
target $Kw$.
* At 4045–4110, on a solution a member $k\in K$ fixing one output
gives a two-term relation by applying $k-1$. The differences
$(h_i^{-1}kh_i-1)v_i$ range over finite sets by normality,
so a single null-density exceptional set suffices for all $k$.
The stabilizer cores are open normal subgroups of finite index
in $K$. Conjugation of such subgroups factors through $\Lambda$.
The quotient by the stabilizer of $K_1$ is thus a legitimate
abelian target for the finite-defect atom lemma, and the
occurring cosets are finite there. After fixing errors the core
intersection is normal in the restricted group and fixes the
generated module, as the group preserves each of these cores.
* Passing to the centralizer of the resulting finite kernel costs
finite index. The time of a lift may change in this passage and
the subsequent ones. Keeping $q^{-2}$ in the normalization
preserves all the required tests under these changes. A longest
nonvanishing product of the augmentation generators of the central
$\ell$-subgroup gives actual vectors of the original module.
The two-term exclusion ensures all three entries survive.
The remaining characters have order prime to $\ell$. The lifts
of $\Lambda_c^e$ are central, and all commutators are scalar on
each character subspace. The projective theorem allows zero
entries in a surviving tuple. Intersect the resulting finite-index
subgroups over those finitely many characters, then use faithfulness
of scalar extension to recover commutation on the original generated
module. This justifies applying the linear finite-defect lemma
using the original no-atom bound for actual vectors.
* At 4181–4243, $L_n$ is a stabilizer on the set of finite
$K$-orbits. The ranks of the quotients by these stabilizers are
bounded by the rank of the finitely generated error group.
Maximal rank gives $L_n/L_j$ torsion for $j\ge n$. The projected
cocycle range $S(u)$ modulo $L_n$ takes only finitely many values.
Ergodicity puts them in a single translation class, giving a
finite-valued choice $b(u)$, and the corrected cocycle lands in
the finite stabilizer of the reference set. Its range modulo
$L_j$ is finite and lies in a torsion subgroup, hence generates
a finite group there. The new group $D\times\sigma^{-1}L$ can
use $q^2 R(g)$ for its action. The finite basis changes leave
the counting estimates intact.
* For the quotient estimate, a non-injective orbit map in the
time variable gives $g$ fixing a class $z$ with time $t\ne1$.
On $\Sigma$, $g-1$ is invertible since on each finite orbit span
$g$ acts by $t^2$ times a finite-order operator. This gives the
unique lift $v'$ fixed by $g$. In the conjugacy coset $gK$ the
possible values of $(gk-1)v'\in\Sigma$ are finite. Their joint
normalized orbit span is finite dimensional with finite normalized
action, so the inverse operators required here lie in a fixed
finite list on that span. This bounds the number of upstairs
targets over each target class uniformly.
* At 4306–4417 the factor $V_0$ contains the remaining coordinate
$y_s$, the two other bases and frames. Every difference class
indicator used is $V_0$-measurable. Multiplication by the
zero-class terms cannot move a nonzero class to zero. Testing
the nonzero classes uses genuine translates of the relative
product and finite linear approximants in the remaining slot.
The uniform orbit estimate and bounded multiplicity of times for
a fixed slope give (M2). The comparison factor contains the whole
base array, as required for the preservation property with $Q^*$.
Thus zero conditional expectation persists over $V_0\vee Q^*$,
whereas on a matched event the product is already determined by
$y_s$ and $Q^*$. The contradiction is legitimate on that event.
* At 4434–4446 a finite frame has uniform measure in each fibre.
For any invariant event its fibre mass is constant by ergodicity
of the base and a multiple of the reciprocal frame size. This
bounds the number of ergodic components by the frame size.

## §16, label geometry

* For the two-coordinate operator the counting kernel is bounded
by $1/\rho(A)$ because the unconditional $u_1,u_2$ law is product
and each first label has only one target at any fixed parameter.
Counting measure is $\sigma$-finite. Isometry of $K$ on the
relevant range and equality in Jensen give
$Mf(y_2)=K Mf(y_1)$. Commutation gives the adjoint transport of
the kernel vectors by testing against a countable dense set.
The associated bijection transports all the marked tables since
one parameter works simultaneously for every countable label and
preserves all group relations.
* At a fixed typical difference $d\in A$, the two base points
are independent conditionally on their rotation points.
Invertible deterministic transport then makes each table
almost surely constant at its own rotation point. This uses
independence before choosing any labels conditioned on those
tables. For the group of transports, a compact set with positive
Haar preimage exists by Lusin. The generated open subgroup
projects onto the rotation group by positive measure and the
dense rational subgroup. Products of the compact set and its
inverse project to a neighbourhood of the origin by Steinhaus,
so finitely many translates supply a compact source for a
Borel section.
* For the kernel $N$ of projection first take a countable dense
subgroup. The unmarked sets are closed discrete away from zero
by the positive $L^2$ test scores. Continuity then gives
preservation for the entire kernel. The displacement bound at
any matched orbit point transports by normality. Small chains
propagate point-fixing to their component, so the kernel
commutators fixing the two chosen points fix their components
and all rational translates. Consequently the restricted group
is abelian. The quotient by the common point-fixer is countable
and discrete. The marked assertions now require only countably
many simultaneous section tests and ordinary Fubini. The compact
product of finite permutation groups permits a measurable choice
by the stated finite extension tests.
* In the final lift the discrepancy between
$s(z-z_0)^{-1} S_q^{-1}s(z+\alpha(q)-z_0)$ and
$S_q^{-1}s(\alpha(q))$ lies in a compact triple product of
section ranges intersected with the closed kernel. Its image
in the discrete quotient is finite. This is uniform in $q$.


## Replacement for §13, exploration/primary-profile-short.tex

* At each level the effective group is an image of the finitely
generated group from the primes up to $2N$. Its subgroups and
quotients in this proof are finitely generated. The homomorphism
appearing in the finite-atom test has that effective target.
* The structured finite characters form a subgroup because
bounded prime discrepancy is subadditive under products after
discarding the finitely many ramified primes. Uniqueness on
common units gives the local maps by duality. For every character
nontrivial on $F^0$, failure of interval cancellation in any fixed
progression leads to a fixed Dirichlet twist by orthogonality on
units after removing the common divisor. A bounded frequency in
the Halász conclusion tends to zero at the required rate by
raising the two finite characters to a common power. This forces
the restriction to $F$ to be structured. Arbitrary lifts from
fixed finite quotients of local units cause no problem, since
truncating the valuations reduces their values to fixed residue
tests. The residual map may fail to be multiplicative upstairs,
but the comparison of laws only uses its Fourier coefficients.
* For characters killing $F^0$ the residual really is multiplicative
in the requisite quotient. After stabilizing the prime memberships,
the fixed tail can be discarded at arbitrarily small cost by counting
multiples. A prime that is eventually present but absent at finitely
many stages can simply be included with trivial factor at those
stages. The moving remainder has bounded reciprocal sum with
minimum tending to infinity. The comparison therefore holds
in every fixed small-prime residue class. If even one large-prime
unit character is nonprincipal, a single small local expectation
suffices for each full product. Its uniform smallness follows
from the Gauss bound in each fixed progression and the linear
forms replacement lemma. With no such character, the
$O(p^{-2})$ bound follows from equal marginals and the probability
of at least two positive valuations, which is summable.
* Uniformity in the original atom lower bound is required only
for the cutoff $P$ and the passage back from residual to original
labels. Uniform comparison for fixed tolerance in the filtration
lemma follows by contradiction along a sequence. Apply it
conditionally on each of the finitely many retained small-prime
cells. Their number may depend on the first atom bound. The
minimum mass of any fixed retained positive-probability cell
is positive along the subsequence, and success in the residual
model has total mass at least $\delta/2$. In the determinant
argument at $p=\ell$ it is valid to choose the finite unit quotient
as the product of the bounded torsion factor with the procyclic
factor modulo $\ell^m$. Lifting the two independently supplies
at most a bounded constant times $\ell^m$ possibilities, including
when their images overlap. This clarification is now present.
The ratio of products of forms has atomless pushforward on
the procyclic coordinate, since the fibres are countable unions
of level sets of a nonconstant rational function. This supplies
the uniform determinant argument of the longer proof.

## Early sections used by the transport argument

* In §§2–4 the pairwise independent forms $m,n,m+n,m-n$ and the
irreducible form $m^2+n^2$ fit [Frantzikinakis, Klurman and Moreira,
Theorem 3.1](https://arxiv.org/pdf/2407.08360#page=12).
The passages to congruence classes and homogeneous polygon sectors
are justified by the forms of this result used in the paper and
the stated approximation arguments. Frantzikinakis Proposition
5.4(iii) and Corollary 5.5 apply to arbitrary multiplicative
actions. The eigencharacter twist is again a multiplicative action.
The prime $2$ causes no mismatch in the first normalization because
$q_1$ is divisible by four and $b\equiv q_1/2\bmod q_1^2/2$.
Ordinary successive limsups precede the nested generalized limits,
so reverse Fatou applies whenever spectra are integrated.
* For §5, condition on $z,x,y,c,d$ in the displayed square.
Hypothesis three gives the four operator restrictions and their
adjoints with exactly the conditional column-pair marginals required.
Computing both cross terms yields $FN=KG$ and $F^*K=NG^*$.
Any three of $x,y,c,d$ have product law, so each fixed positive
square follows by Fubini and the essential range span already
obtained after restriction. The resulting polar unitaries obey
$AD=CB$. At a typical fixed $z_0$ this holds throughout a product
of conditional pair supports by continuity in the strong topology
on unitaries. The individual marginal laws are independent of $z$.
After choosing reference identifications the supports at $z_0$
are diagonal, and the two single supports commute. Returning to
general $z$ gives the two invariant-law identities. Independent
unconditional pairs permit their extension over both supports.
Averaging an injective positive trace-class operator gives the
common eigenbasis. The range-span argument then recovers the
row and column exact lines.
* For §§6–9 a component is used only after passing relative square
spectral vanishing to almost every component on a countable
centered algebra. This avoids interchanging an ultralimit with
disintegration. The enlarged base containing a second slot
gives an admissible object because of the product conditional
pair laws. The two-column parameter posterior follows from sating
the corresponding two-coordinate field together with the
one-slot base disintegrations. Ergodic components support
simultaneous zero-one tests for line incidence, with a countable
list after using independence in the first position. Counting
measure on label arrays causes no posterior reweighting wherever
a specified matched row determines its partners uniquely. The
projective sampling argument permits both the high-span and
low-span alternatives with a fixed finite list of coefficient
tests.

Across these additional dependencies I found no definite logical
error. This is a check of the stated deductions. It does not verify
the cited papers internally.

