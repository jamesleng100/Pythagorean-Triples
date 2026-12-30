# Review of the descent and actual equation arguments

I audited the local comparison and marked construction in
sections/descent.tex at 24230c94, the quantization theorem in
sections/actual.tex at fcce3c72 and the additions through the
exact individual test, and sections/suspension.tex at 83db9d6c.
I find the comparison and quantization sound.

## Conditional comparison

The correct sated object for this construction is the one from
the proof of the simultaneous representation theorem, sated among
all admissible objects. A mere object satisfying the theorem's
conclusions is not enough. Nor is it necessary to use the later
ergodic sating variant. In particular $Y\times_XY$ does not have
to be ergodic.

Under the original relatively independent product its law of
$(x,u_1,u_2)$ is $\int\mu_b\otimes \nu_b\otimes\nu_b\,d\beta$.
In fact each $u$ given $x$ has law $\nu_b$ and the two samples
are independent given $x$. The marginal of either $y_a$ given
the two $u$'s is $\eta_{u_a}$ by conditioning the other sample
on $x$. Thus the preservation lemma applies to the projection
onto either copy of $Y$ using the common factor $U_a$ and
starting at $U_1\vee U_2$. This verifies the required law given
$V$. The extension with the second state in the enlarged base
would generally not be admissible because the two states share
$x$. It is never used.

The row law given $E$ uses satedness at $\mathcal Q_\tau$.
For a pair of columns the conditional product law given $E$
uses $M(Z|V)$ followed by preservation, without any assumption
of independence within one column. For conditioning further
on the second row, the satedness identity for
$\mathcal Q_\tau\vee\mathcal O_J$ says the row law given $E$
and that pair of columns depends only on the second states
of these columns and the parameter. Conditioning the product
law of the columns on those two separate entries gives precisely
the product of the two individual conditional laws. All
identities persist on reducing to the specified distinguished
triple.


After projecting an exact match, the three equations
$A_iA_j=c\overline{A_k}$ hold in the second-row law. Its
pairwise independence gives $a_i a_j=a_k$ for their $L^2$
norms, hence all zero or all one. A visible first line gives
a conditional expectation of positive norm since projection onto
the shared $x$ is unchanged. Equality of norms then identifies
the first and second phases in the column law itself. The
transfer property is measurable using the countable lists,
since equality up to scalar of two unit phases is an integral
test of modulus one. Given the old row parameter, the law of the
column parameter is its law over the single shared $u$ by
singlecross. Every positive-conditional-probability occurrence
therefore forces this property for almost every column parameter
over that $u$. Reversal yields simultaneous bijections, again
by countability.

Bessel bounds multiplicity for equal projections modulo
unit scalars including their norms, not just for equal rays.
The text correctly retains the norm until orthogonality is
proved. For a fixed projection of positive norm $a$ there can
be at most $a^{-2}$ copies. The conditional independence over
$b$ gives a deterministic multiset there, measurably coded by
the enumerations at thresholds of coefficients against a dense
countable list. Orienting all copies by that common projection
removes the scalar. The unordered list therefore agrees for
two independent draws over $x$ and so is $x$-measurable.
The $\sqrt k$ normalization, orthogonality, and transport all
follow. If some multiplicities vary unboundedly over $b$, one
can apply the conditional-mean comparison on each multiplicity
level separately.

## Marked procedures and actual equations

Including the auxiliary marks for all listed maps and shifts
preserves invariance of the joining by the change of variable
$s\mapsto sq$. Fixed marginals of the state variables allow
all their measurable tests alongside continuous mark tests.
For each fixed sampling choice the marks are bounded functions
of the initial $U$. Pairwise conditional product laws thus
hold also over the marked base by the same absolute conditional
error bound. The tower, energy argument, and comparison all
apply provided the new object lists the maps from every
projection, as specified in the text. This covers even the
possibly discontinuous weights detecting $|F|<1$ in the next
section. For descent alone an independent-copy proof dispenses
with the marks and gives a stronger sorted-profile inequality.
I wrote that optional version in review-descent-replicas.tex.


The second construction starts with the original sated $Y|U$
in place of $X|B$. Its enlarged system is still an admissible
extension in the old category since the old conditional law of
$y$ given $\widetilde U$ is $\eta_u$. It must retain the old
procedures with precisely the old weight prescriptions and
lists, with the new ones separate. The proof does so. Old
satedness for the parameter field gives persistence of each
old exact relation. Old satedness for the singleton state field
makes the old parameter law given $\widetilde y$ equal to the
old one given $y$, which depends only on $u$ by the marginal
identity. Thus positive conditional occurrence survives over
$\widetilde u$ almost surely. This is the essential step for
including the old sections in the common list.

The nonzero weighted integral forces a positive row match
event because the common list is orthogonal, and either exact
or inactive at the indicated triple. The event can be joined
with a specified column occurrence by singlecross. The row
edge transfer of an exact line multiplies its partner's conjugate
by a unit scalar after conditioning on the third row cell.
Intertwining of the column-active projections in the crossing
proof therefore propagates column activity to both other
positions. Conjugation preserves activity and the common list
dichotomy gives exactness. The needed intertwining is proved
inside Proposition cross even though the displayed statement
of that proposition mentions just the projections and their
intersection.

The key return to the sampled times uses only bounded tests
$A_i$ of individual columns and the continuous function $|w|$
of the mark. Consequently it is an identity for the joining,
with no illegitimate substitution of the discontinuous
nonexactness test after taking a limit. For each fixed set of
sampled indices the three exact phases transport into the same
group of exact lines at the one column parameter and the same
slot $a$. Their product is a phase in that group. Its mean is
zero or has modulus one, computed with the enlarged marginal
law projecting to the old fibre law. The defining weight is
then zero at those actual indices. All exceptional sets can
be taken simultaneously for countably many times. This proves
the quantization exactly as stated, including near-unit but
nonconstant phases.

If the original list has no distinguished triples at all, its
retained lines are just the constant, so the assertion is
immediate. One may add that trivial case before selecting an
old occurrence.


## The table on the original base

The compact product of within-block permutation groups acts on
the possible joint laws of $x$ and the ordered visible phases.
Each comparison coordinate in the lexicographic canonicalization
uses finitely many blocks. The successive minima are measurable
and their simultaneous attainment follows by compactness.
After that canonicalization the transfer belongs to the
stabilizer $K_b$ of the law. Conditional on $x$, two independent
samples lie in the same orbit almost surely. These orbits are
compact, and invariance of the conditional law follows by a
countable dense subgroup for each typical $b$. There is a
unique invariant probability on one compact orbit. For an
orbit of $d$ coordinates inside a block of size $k$, its
average equals the conditional expectation of any one of
those coordinates. Their norms are $1/\sqrt d$ and $1/\sqrt k$,
respectively. This proves transitivity without assuming
that the individual coordinate values are distinct pointwise.

Each representative section with bounded multiplicity is a
bounded finite sum of old phase sections with measurable
domain indicators. The quantization error estimate survives
all these bounded base restrictions. Individual choices of
transport permute the copies in their own slots, so the total
sum of constant-product terms is independent of the transport.
The no-atom conclusion holds for arbitrary monomials, even when
their means are nonzero and distinct monomials need not be
orthogonal. Subtracting their conditional means and exhausting
bounded-size target orbits with variance bounded below gives
the required implication by the first mixing estimate.

In the individual-test formula, the supremum norms of the
finite approximations may grow with $R$. The bound for the
designated slot is homogeneous in that test, so the error there
only incurs the two fixed partner supremum norms times the
remaining coefficient supremum. Its fibrewise tail tends
to zero by Bessel and is dominated by the original test bound.
Approximating arbitrary partners one at a time is justified
by the same argument. This proves the claim without assuming
the closed linear span of all projected lines is a factor.


## Suspension and further consequences

The ordinary limit for the suspension uses only a finite family
of shifts on each compact subinterval of slopes. The base
localization is valid since every other pair of ratios has
strictly monotone logarithm with nonzero derivative in the
interior. After fixing the two integer differences to equal $r$,
the signed cutoffs imply $|u-u^*-r|=O(\delta)$, hence $r=0$.
The Lebesgue point estimate then controls precisely the one
remaining coefficient. For base coefficients both inverse
densities on the positive log axis are strictly decreasing, so
the sine transform has the required sign by pairing consecutive
half-periods.

The common-remote-coordinate argument applies for any number
of copies over the base. Approximation by finite-coordinate
maps in probability can be made before applying any of the
fixed set operations. Their shifted errors have exactly the
same probability by invariance, and the set operations are
continuous on compact bounded-cardinality hyperspaces with
empty set isolated. Tightness is automatic since the $u$
marginal is fixed. In the limit, independence and closed
inclusion force a finite conditional support. The invariant
equality test on the relative square then makes the conditional
law a point mass. This proves item 2. In fact the finite set
is contained in $\{0\}$ by a logarithmic Weyl test on the base,
as written in review-suspension.tex.

I also wrote three consequences for a trivial base.

* review-descent-htrivial.tex gives a quantitative Haar coset
  obstruction for ordinary mean absolute correlation. If each
  nonidentity time is ergodic the spectral measure must have a
  component absolutely continuous relative to full Haar.
* review-ordinary-mixed.tex proves the mixed torsion extension of
  the proposed ordinary transport. The key identity in a commuting
  module is $(x-x_0)M\subseteq Rv_2$ for every solution, where
  $Rv_2$ is torsion-free by prime-order exclusion. Hence every
  torsion vector would have a fixed target for all solutions.
  In the compact-kernel case central commutators trivial after
  rationalization already kill the tuple, by applying their
  difference from the identity to the original equations before
  rationalizing. Thus no automatic passage of no-atom estimates
  to a rationalized quotient is needed.
* review-ordinary-blocks.tex removes cancellation in the
  trivial-base table assuming these ordinary transport results.
  Active blocks inject into rationalized monomials by applying
  simultaneous kernel permutations and excluding a nonzero
  torsion difference tuple. The active triples have a common
  size $k$ and table magnitude exactly $1/\sqrt k$ whenever
  nonempty, off a density-zero set. This gives the minimal
  ordinary factor in each position by testing fixed partners.
  The temporary merged test build with all these additions
  completed in 207 pages without warnings.

