# Independent audit of the proposed 65-page and 68-page combinations

I assembled both versions separately from the root 72-page source and
inlined every replacement. The three-pass builds at `/tmp/review-65.tex` and `/tmp/review-68.tex` have 65 and 68 pages, respectively.
Neither final log has overfull boxes, undefined references or warnings.
An independent scan gives 132 distinct labels in the first version
and 136 in the second, with no duplicates and no missing labels.
The files below are identified by the first twelve SHA-256 digits.

| File | Version |
|---|---|
| finite-colours.tex | d860b0195b68 |
| primary-profile-short.tex | 544309792be5 |
| primary-defect-short.tex | 208af38bc9ec |
| sensors-compact.tex | 251119b97712 |
| sensors-fields.tex | 3e79bf8c2826 |
| slopes-fields.tex | e69ca454093b |

All references below use the individual file line numbers.
I checked the mathematical interface of each replacement against
the unchanged manuscript, including the external statements needed
at the points where the new reasoning departs from the original.
This is an audit of proposed research arguments. The older
review-arithmetic.md covers relevant dependencies in the longer source.

## §17, the compact face proof

### 1–107 and 109–165, scalar consequence, generic sampling and grids

* The assertion needed in §10 is exactly the fixed-field implication
$(\mathrm S_\ell)$ at lines 2036–2045 of the root source. Passing to
an algebraic closure retains a fixed homomorphism and does not alter
its point masses or the finite-value property. If diffuseness fails,
the first assertion of the shortened finite-atom lemma applies on
$[\lfloor CN\rfloor]$ along a subsequence. Negative inputs just
duplicate the positive ones, and the zero input adds one point.
Every bounded-order subgroup so obtained lies in the roots of
$X^{M!}-1$ within the fixed field. For any finite prime cutoff the
exceptional reciprocal sum is therefore bounded there by the same
constant. Monotonicity gives the required full reciprocal sum. No
claim about a common finite subgroup across varying fields is made.
* The two-rotation argument uses only the CRT and incidence paragraph
of the derivative theorem. The selected primes and rotations are
fixed before the subsequence, so the eight forms are fixed. A
coincidence of two directions would give a rotation angle divisible
by $\pi/4$, forcing the norm ratio to be a rational square or twice
a rational square, impossible for distinct odd primes. All eight
coefficients/factors needed to solve for the first value are nonzero,
including when $\ell=2$, since the argument of $\lambda_N$ is a
positive rational and $\lambda_N(2)$ is a unit. Dilation by $M$
multiplies the whole four-product equation by $\lambda_N(M)^2$.
Two distinct kernel directions guarantee that the rational map
$V$ has rank two, and clearing a rational right inverse and adding
five independent integral kernel directions gives the required
$\gg N^7$ distinct preimages. The integrality test for $L_j(V(t))$
itself omits the coordinate $t_j$ for $j\ge2$.
* A generic sample excludes every family of density tending to zero.
Any set in the ultrafilter consequently has positive upper density
along some subsequence. That is all that is ever used. The filter
may include countably many large-shift conditions with densities
tending to zero as the number of conditions grows. Every finite
subcollection must be dense, which is enough even after removing
finitely many prescribed negligible sets. No countably additive
measure on the resulting common event is assumed.
* For algebraic determination the nonzero-coefficient condition is
tested at the chosen sample. Clearing finitely many denominators in
the data then gives a single polynomial and a nonvanishing condition
on a dense family. Constants depending on $N$ enter as constant
functions. If the base is the algebraic closure of the field generated
by the permitted data, transitivity of algebraicity first removes
the closure. The joint field can be very large. Each dependence
witness still involves only finitely many of its named generators.
* In lines 125–135, total degree and tuple length bound the number
of coefficients. In an ultraproduct of counterexamples to the reverse
degree bound those coefficients come from the base ultraproduct.
Nonvanishing of a coefficient after substitution and algebraic
independence of the target tuple transfer, the latter by testing
each finite degree separately. The two equal lengths give algebraicity
in the reverse direction, and finitely many reverse witnesses
transfer back, bounding the total extension degree by the product
of the individual degree bounds. This handles inseparability too.
* The finite pattern result needed in lines 139–165 is the
[Furstenberg–Katznelson multidimensional Szemerédi theorem](https://doi.org/10.1007/BF02790016),
also stated in [Tao–Ziegler, Theorem 1.2](https://arxiv.org/pdf/1306.2886#page=1).
The average count over translated small boxes is exactly
$M^m|E_N|$. The ambient number of translations has an upper bound
independent of $M$ after rescaling by $N^m$, so one can choose a
fixed density first and $M$ second. For a nonzero integral pattern
in $[M]^m$ the positive dilation $j$ is at most $M$.
Given a resulting start and step, fixing $j$ and the local
starting point recovers the small-box start and step. This proves
the claimed multiplicity bound. To add a column, apply the same
statement to the enlarged tuple, leaving all previous step
coordinates fixed. Membership of its translates ensures all
combinations of the old columns with the new column.

### 287–365, choosing and probing a minimal face

* The least $d$ exists among all permitted subsequences and bounds.
Diffuseness excludes $d=1$ because a fixed-degree nonzero polynomial
in one unknown has at most that many roots. An empty face list
allows freezing its omitted coordinate by averaging. Absorbing
this constant into one remaining variable preserves the omission
property of every other list. Thus all lists are nonempty.
The second minimization is solely on $r$. New lower lists may
have arbitrarily many entries as long as their lengths are bounded
on the chosen subsequence.
* For a fixed axis $i$ impose all shifts with $0\le j,k\le s_i$.
At $k=j$ the last coordinate is unchanged, so the $s_i+1$
outputs use one common list of length $s_i$. Over the field
generated by the other lists and original polynomial coefficients,
their transcendence degree is at most $s_i$. One of the outputs
is therefore algebraic over the other outputs and the named data.
Clearing that one witness gives the claimed elimination on a dense
family. The chosen index may depend on this sample but is now fixed.
* The recentering is invertible because $u_0=0$. The new auxiliary
positions are absolute positions. For the recentered first index
$j$ and any other $k$, the shift of the last coordinate is
$u_k-u_j=a_{ik}-x_i^{\rm new}$. These are exactly the second
memberships in (probetwo). The recentered tuple with its older
parameters belongs to the old family, retaining all earlier
eliminations. The finitely many witnesses and the final family
are fixed before either prime is chosen.
* For $y=S(X)+z$ the prime-incidence count has mean
$H+o(1)$ and variance at most $H+o(1)$ on the surrounding box,
since the list is fixed. Chebyshev leaves $O(1/H)$ of the box
below $H/2$. Choosing $H$ in terms of the family density ensures
the total preimage count exceeds twice the box size. The preimages
all lie in that same box, with coordinate $T$ replacing $y$, and
there are finitely many. Hence some two have dense intersection,
and the pair can be fixed along a subsequence. Both primes may be
arbitrarily large, independently of their ratio.
* In the grid construction the shifts in $T$ are integral because
$H_i=pq h_i$. For each individual $(\delta,j,L,L_0)$ one imposes
its own integral shift on the overlap family, thereby obtaining
both memberships for that shift and retaining the one needed.
The density constants may depend on all these chosen maps.
The subsequent field-degree bounds do not.


### 367–451, independence and uniform field degrees

* A dependence between the $r$ entries of $Y_{\delta,v}$ over $K$
gives one entry algebraic over the rest and finitely many functions
each missing a whole vector $h_i$. Take the corresponding witness
before freezing. Keep just the one $t_j$ and one coordinate of
each $h_i$ with nonzero coefficient in $v_i$. All these changes
are diagonal with fixed nonzero coefficients, so the dense family
remains dense in a box of size $O(N)$ and none of the omitted
coordinates re-enters a lower function through the change of
variables. Arithmetic subgrids cause no obstruction, because a
function on a projected subgrid can be extended arbitrarily.
The other $r-1$ outputs now depend only on $X'$. This violates the
minimality of $r$. In particular the argument also covers $r=1$.
* At $(X+W(v),z_{\delta j})$ each original $G_i$ misses $h_i$,
since $z_{\delta j}$ uses the unshifted $X$. Original witnesses
of fixed total degree determine $Y_{\delta,v}$ over $K(U_v)$.
The equal-length observation gives a joint bound in both
directions independent of $p,q,v$.
* For independence of three tuples on one axis, suppose that one
entry is algebraic over the others and the lower data. Take this
witness before freezing. On the special axis first change the full
three-coordinate vector to the three shifted $x_i$ values.
This is injective since the three coefficient vectors are
independent over $\mathbb Q$. Only then freeze the other two
new coordinates. The other two tuples now omit $x'_i$.
A function missing the original special vector still omits
$x'_i$. A function missing a different vector still omits the
free coordinate of that vector, even if it uses the whole special
vector. Leave one $t_j$ free and use $\delta=p$ so that the new last
coordinate is also free. On the dense image the selected entry
of $F$ is determined using the other $r-1$ and lower functions.
To compose with the original determination of $Y$, take a generic
sample of this image, use transitivity of algebraicity, and transfer
one witness back. This avoids any difficulty from degeneracy of a
specialized resultant. The dependence witnesses in these contradiction
arguments may depend on the fixed indices, which is harmless.
* For addition with $u,u',u+u'\ne0$ let $t=u\cdot H_i$,
$t'=u'\cdot H_i$. In the elimination at $(X(t),z+t')$ the retained
$G_k$ with $k\ne i$ miss $h_k$, both at the central and supplementary
positions. Supplementary $F$ lists miss $h_i$ since their axis
positions are the absolute parameters $a_{il}$. At such a position
$a$, the output agrees with that at $(X(t'),z+a-x_i)$. Membership
of the latter follows by applying the shifted membership in
(probetwo) to $(X(t'),z+t')$, because the new axis position there
is $x_i+t'$. In particular the last coordinate $z+a-x_i$ is free
of all the $h_k$. Thus these additional outputs have fixed degree
bounds over $K(U(u'))$. The elimination witness then determines
the desired output over the two input tuples and these additional
outputs. Applying this to the fixed number of tests and using the
reverse bound gives the uniform addition bound, including proportional
or repeated input indices. All degrees use only the witnesses fixed
before selecting the primes and the equal-length observation.
* Simultaneous dilation gives the exact proportionality of the two
output tuples by multiplicativity, also if an argument vanishes.
The two nonzero multipliers are in $K$ since they depend only
on $N$. For instance $[K(U_p,U_q):K(U_p)]$ is bounded by first
adjoining $Y_p$, hence also $Y_q$, and then $U_q$. This multiplies
two common degree bounds and gives the same bound in reverse.

### 167–285 and 453–467, group configuration and slopes

* Pair and singleton ranks follow by extending any independent
index list to an independent triple. For independent $u,v$ the
rank of $u,v,u+v$ is $2r$, so every pair in it algebraically
determines the third. Apply the same fact to $u+v,-u,v$.
It puts $X_{-u}$ inside the closure of $(X_u,X_v)$. Intersecting
with the analogous closure for a third independent index gives
the closure of $X_u$ by submodularity of transcendence degree.
This proves interalgebraicity for opposite indices. Repeated
addition handles every nonzero integer multiple, and clearing
denominators then gives the full rational rank formula. For two
distinct planes the same dimension computation makes the
intersection of their algebraically closed fields exactly the
closure of the common line.
* The six-output identity does require explicitly invoking
[Bays–Hils–Moosa, Theorem C.2](https://arxiv.org/pdf/1502.06521#page=30).
[Bays–Breuillard, §3.0.1](https://arxiv.org/pdf/1806.03422#page=18)
states the commutative conclusion with only three output points.
It explains just before Theorem 3.3 how the type-definable group
is definable and then definably isomorphic to an algebraic group
over the algebraically closed base, for arbitrary algebraically
closed fields. Applying these facts to the whole six-point output
preserves interalgebraicity of every corresponding point and all
the group identities. For the saturation hypothesis first pass
to the imaginary expansion of algebraically closed fields and
choose an independently extended algebraically closed base of
sufficiently large transcendence degree, inside a further ambient
field. This preserves the ranks and degrees by linear disjointness
over the original algebraically closed field, including inseparable
degrees. The shortened version cites the correct six-output source.
* With $a,b,x,c,y,w,z$ at indices $1,2,3,12,13,23,123$ (subscripts
meaning sums), the six lines are $abc,axy,byz,cxz,awz,bxw$.
The other triples are independent by their rational ranks.
The exceptional triple $wcy$ even has determinant of absolute
value two in the rational index space, so this applies in
characteristic two as well. The primed identities in Theorem C.2
give $A+B$ and $A+C$ as claimed.
* For the genericity adjustment, independence gives the full
product of the two loci as the joint locus. Addition maps this
product into the closed locus of the sum by density. Each fixed
translate of $V_B$ has the same dimension as that sum locus, so
the inclusion is equality. The closed subgroup generated by
$V_A-V_A$ is connected because that difference image is irreducible
and contains the identity. It has dimension at least $r$ and
preserves $V_B$, giving dimension at most $r$. The same argument
with $C$ works with this very subgroup. The loci are therefore
three cosets, and translations by base points leave all required
algebraic closures unchanged.
* The intersection propagation also works backwards. To recover
$v_n$ from $u_{n+1}$ intersect the planes of $u_{n+1},e_1+e_3$
and $e_1,e_2-e_3$. To recover $u_n$ intersect those of $v_n,e_3$
and $e_1,e_2$. Each proposed group point has full dimension by
the independent summand $B$. For every nonzero integer $n$ the
independence of $nA+B$ and $B$ now forces $nA$ to have dimension
$r$. Thus multiplication by $n$ is dominant with finite kernel,
hence an isogeny. This argument uses all $n$, including powers
of $\ell$.
* [Milne, Theorem 8.27](https://www.jmilne.org/math/Books/iAG2022.pdf#page=165)
and [Corollary 16.15](https://www.jmilne.org/math/Books/iAG2022.pdf#page=340)
apply to the connected commutative algebraic group over the
algebraically closed field. The positive-dimensional unipotent
part would be killed by some power of $\ell$, already excluded.
The remaining affine part is a torus of dimension $t$.
[Milne, Abelian Varieties, Theorem 7.2](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=39)
gives $p^{2(r-t)}$ points of prime-to-characteristic $p$-torsion
in the abelian quotient. Each lifts in exactly $p^t$ ways by
surjectivity of multiplication on the torus. Multiplication by
$p$ is separable by its tangent map, giving the stated field degree.
* For $L_n=\operatorname{acl}(k,X_{-ne_1+e_2})$ the two pairs
$(Y_n,nA)$ and $(Z,B)$ are each independent of $L_n$, so extending
constants preserves their relative indices. Over $L_n$ one has
$L_n(nA)=L_n(B)$ since $B-nA\in G(L_n)$. The numerator and
denominator of $R_{L_n}(Y_n,Z)$ are bounded separately by $D$
using $ne_1+(-ne_1+e_2)=e_2$ and $e_2-(-ne_1+e_2)=ne_1$,
with both signed auxiliary tuples in $L_n$. When taking the
ratio for $q,p$, the factor $R_k(Z,B)$ cancels. The middle
factor is $R_k(qA,pA)=[k(A):k(pA)]/[k(A):k(qA)]$, in this order.
Thus both integer factors outside the prime power are bounded
by $D^2$. On the successive axes the same valuation $v_p$ gains
at least $r$ at each step for $p>D^2$. The direct simultaneous
comparison has numerator and denominator bounded independently
of the prime threshold. This is a contradiction with no
assumption that $p/q$ is large.


## §13, comparing the residual labels after the local multipliers

### 1–88, large atoms and moving primes

* The dual may be restricted to the subgroup generated by the
countable data. A mass at least $\delta$ gives collision probability
at least $\delta^2$, hence a positive lower bound in terms of
$\delta$ for the set of characters with modulus of the mean at
least $\delta/2$. [Balog–Granville–Soundararajan, Theorem 2.1](https://dms.umontreal.ca/~andrew/PDF/MultAPs.pdf#page=8)
permits a fixed sufficiently large truncation parameter depending
only on $\delta$. For unit phases the squared prime distance in
(halaszbound) is twice the distance in that result.
* The positive-overlap set has measure at least that of the
good set by integrating its autocorrelation and using the
trivial pointwise bound by the good-set measure. Translation
continuity gives openness. A shortest path has disjoint
translates of this neighbourhood at every third vertex,
because intersection would give a subpath of length at most two.
The resulting uniform bound on the number of summands transfers
the Halász estimate to the open subgroup. Frequencies can be
chosen measurably by compactness and continuity of the finite
prime sum. Approximate additivity with error $O_\delta(1/\log N)$
follows by comparing the three phases and applying the displayed
prime estimate to the frequency discrepancy. For bounded real $s$
the usual prime-number theorem with error supplies an integrable
error in partial summation here, uniformly for such $s$.
Integration of approximate additivity thus removes the frequency.
For each prime value outside the annihilator the mean squared
distance from one is two. This proves exactly the bounded
subgroup assertion retained in this shortened lemma.
* The moving-prime character tests have bounded squared distance
to one because their entire prime support has bounded reciprocal
sum. For fixed modulus the convolution coefficients $h(n)$ of the
proof of (ldind) are supported away from all its prime divisors
eventually. Counting multiples therefore gives identical residue
averages up to $o(1)$. The bound $\sum_{n\le CN}|h(n)|=o(N)$
uses $|h(p^j)|\le2$, multiplicativity on coprime factors,
$\sum_{n\le CN}|h(n)|/n\le\exp(O(\sqrt{\log\log N}))$ and
inserting the $\log n$ weight via exact prime powers. These
are uniform for the stated reciprocal-sum bound.
* The replacement used here and again at 228–246 and 269–279
is legitimate for varying phases by [Frantzikinakis–Host,
Theorem 1.1](https://arxiv.org/pdf/1403.0945#page=2).
At $s=d-1\ge2$ it gives the decomposition on every sufficiently
large modulus, with structured term bounded by one and fixed
step and variation bounds. The proof of the atomic lemma applies
it to all slots except the designated one on a sufficiently large
prime group. Each mode of the weight can be absorbed by two tests
other than the current difference, since those two reduced forms
are independent. The generalized von Neumann inequality follows
by Cauchy–Schwarz along the other kernels, each giving a surjective
increment in the designated form. Earlier residue replacements
can be handled by their fixed periodic phases on the input
variables. The free variable on the polygonal cells gives
progressions in the designated form of fixed step, to which
the required interval bounds apply. Extra constant tests are
permissible whenever fewer than three forms are in use. Uniformity
over Fourier characters follows by allowing any sequence of them
along a contradicting subsequence.

### 90–176, comparison down an arbitrary filtration

* Fourier discrepancy bounds the discrepancy on any individual
coset of any subgroup by integration over its annihilator.
Intersections of cosets are empty or single cosets. A fixed
finite Boolean combination of boundedly many such sets therefore
has discrepancy controlled independently of the groups and
filtration length.
* Heavy prefixes are nested in the required direction. Events
that a first light prefix occurs in a particular level interval
are differences of heavy-prefix events at its two ends. Thus
the collision event of two such first-light levels in a
low-mass interval also has the requisite Boolean description.
The intervals are bounded in number because all but one in
each greedy block have total mass at least $\epsilon$ and the
large singleton separators number at most $d/\epsilon$.
Independence in the product law bounds the sum of low-mass
collisions by $O_d(\epsilon)$.
* For a singleton high-mass level the success constraint inside
a product of prescribed heavy parent cosets is one affine coset
condition. Excluding the heavy children in a marked slot costs
only boundedly many intersections. In a low-mass longer interval,
if only one slot becomes light, the other slots end heavy. After
prescribing their final prefixes the successful endpoint prefix
in the marked slot is unique. It already specifies whether the
marked slot first became light inside the interval, so there is
no cost proportional to the number of its levels.
* The conditional product-probability argument at 165–174 is
essential. For a fixed marked slot and fixed other full labels,
any successful prefixes for that slot at the tested endpoints
are nested by consistency and uniqueness. They can cross the
light threshold for the first time in at most one interval.
All allowed endpoints there have total mass below $\eta$,
since there is at most one. This prevents the count of intervals
from multiplying the $d\eta$ bound. The resulting quantitative
continuity statement for each fixed tolerance really is uniform
in all input data, by applying the lemma to a sequence of
counterexamples whose Fourier discrepancies tend to zero.

### 181–287, removing the small-prime multipliers

* Extract a single finite group $F$ up to isomorphism. There are
only finitely many characters to classify, so the structured
versus no-further-subsequence choice can be made successively.
Characters differing at some common unit differ on a residue
class with divergent reciprocal prime sum. This proves uniqueness
on common units, and closure under product follows by adding
the two discrepancy bounds with the finitely many exceptional
ramified primes. At the common modulus duality gives the asserted
map into $F/F^0$. Regard this as a subgroup of $H_N/F^0$.
Outside the originally exceptional primes, the finitely many
character-discrepancy sets, and primes dividing the modulus,
the discrepancy $b$ is trivial. Hence its prime support up
to $CN$ has bounded reciprocal sum.
* For a sequence of characters nontrivial on $F^0$, a large
sum on a progression interval supplies a sum on some initial
interval of length comparable with $N$. Divide out the common
factor of residue and modulus and use Dirichlet orthogonality
on units. After taking a subsequence there is a single restriction
to $F$ and a single Dirichlet twist. Halász gives bounded
frequency and bounded prime discrepancy up to the initial
interval endpoint. Extending up to $CN$ costs $O(1)$.
Removing the original exceptional primes also costs $O(1)$.
Taking a common power of the two fixed finite characters makes
the resulting frequency $O(1/\log N)$ by the prime estimate.
The remaining bounded discrepancy implies a bounded reciprocal
sum of unequal prime values because there are only finitely
many possible nonzero distances. This contradicts nontriviality
on $F^0$. Truncate valuations of all fixed local multipliers.
Their possibly nonhomomorphic lifts are then constant on a fixed
finite system of congruence cells. Apply the interval or polygon
replacement before removing the truncation. This is why no
multiplicativity of the unprojected residual map is needed.
* All other character tests factor through $H_N/F^0$, where
the residual really has the product expression at lines 248–251.
The prime discrepancy support can be stabilized pointwise on
a subsequence. The eventually present primes have finite
reciprocal sum by Fatou. At a stage before eventual presence a
prime can simply contribute its actual, possibly trivial,
factor. Outside the eventually present set the active primes
have minimum tending to infinity. The fixed set can be truncated
at arbitrarily small cost by counting multiples. For a single
form the $O(1/p)$ bound here follows from its $O(N)$ fibres on
the polygon and $O(N/p)$ multiples up to $CN$, with a fixed
congruence restriction costing at most its fixed reciprocal
density. The finite set of primes in the unit maps is retained.
After also truncating fixed valuations, the moving lemma on each
remaining cell and the one-variable residue-average estimate
give the same product of moving means in both laws. CRT handles
the fixed cells. Their values may vary with $N$, because their
probabilities converge in total variation on each fixed finite
partition.
* At a prime $p>P\ge\ell$ any character of the tested unit
map factors modulo $p$ since the principal-unit subgroup of
$\mathbb Z_p^\times$ is pro-$p$ and $F$ is an $\ell$-group.
For a nonprincipal character, interval sums through $O(p)$
in every fixed progression are $O(\sqrt p\log p)$ by completion,
uniformly in the character. The fixed progression step is
invertible modulo every sufficiently large $p$. Replacing the
value at multiples of $p$ by a unit-valued multiplicative
extension changes $O(1)$ terms on each such interval. Sign
changes on negative forms give constants on the finitely many
polygonal pieces. The first replacement assertion now bounds
the complete sum, after removal of all zero residues at cost
$O(1/p)$. The independent Haar law has zero local expectation
with a nonprincipal unit character. Thus **one** prime with
such a test makes both products small, without summing the
local bounds over those primes.
* Otherwise only valuations are tested. At a sufficiently
large prime all single valuation laws agree, and any two
positive valuations have probability $p^{-2}$ by invertibility
of the pair of forms modulo $p$. The projected mass on each
profile with precisely one positive valuation equals its
one-coordinate marginal minus the mass with another positive
valuation. Summing the resulting discrepancies and then
including the all-zero profile gives total variation $O_d(p^{-2})$.
This is summable. The nonprincipal-character bound and the
valuation tail therefore give an error tending to zero that
depends only on the forms. The subsequent $o_N(1)$ and the
fixed finite list of small-prime residue cells may depend on
the input subsequence. This order of quantifiers is sufficient.


### 289–474, principal-unit lifting and determinant

* The cancellation of the common hypotenuse after the two
rotations works in a module since both divisors used are units.
For a fixed $N$ the finitely generated algebra over the prime field
localized at the contraction of the maximal ideal is Noetherian.
Every denominator is already a unit upstairs. Its submodule
generated by the two leg vectors is finitely generated. Krull
intersection preserves all distinctions in the finite interval
after one sufficiently high quotient. The images of the prime
values remain principal units. The group generated by the primes
through $2N$ is finitely generated. In positive characteristic it
has bounded exponent at the chosen stage by the Frobenius identity,
and in characteristic zero all effective orbit quotients are
torsion-free by the unit geometric sums.
* At level $k$ take the effective quotient on the two leg vectors.
A vanished vector gives a trivial slot group and its pair need
not be tested. Its atom mass is one. Thus if every vector vanishes
there is no condition or lower bound still to prove at that
level. For the nonzero slots the coefficient of a slot after
fixing its partner is a unit. This gives uniqueness of the
prefix in every effective orbit group, including the trivial
ones at earlier levels.
* On the subgroup fixing $w_i$ modulo $I^{j-1}M_0$ the increment
$(g-1)w_i\bmod I^j M_0$ is additive since the cross term has
the extra factor of $I$. In a product of two lifts the extra
cross term between their increments also lies in $I^jM_0$.
The resulting constraint is affine on the prefix increments.
In particular, at the single new level in lines 456–466 the
constraint, including the previous prefix conditions, is a
coset in the product of the full effective groups. In that
coset a designated entry is determined by the others. This is
the exact hypothesis of the atomic lemma, with all eight
original forms retained if some entries have become trivial.
* For the first claim, intersecting the inverse images of the
bounded subgroups in the individual slots gives a bounded
subgroup of their joint image by injectivity, with reciprocal
sum bounded by the sum of the slot bounds. Its bound may depend
on the initial atom lower bound. Apply the preceding profile
lemma and take the light threshold $\delta/64$ and tolerance
$\delta/8$. There are at most eight slots, so the contribution
from light residual labels on the actual solutions is at most
$\delta/8+\delta/8$ before the small fixed truncation loss
and convergence errors. The success probability in the product
model is at least $\delta/2$ for large $N$. The comparison
is conditional on a fixed finite partition with limiting CRT
probabilities. The number of cells may depend on the initial
bound. The cutoff $P$ does not, by the uniform tolerance form
of the tree comparison and the uniform large-prime error.
Heavy residual values and retained lifts have boundedly many
possibilities at each such stage, giving the asserted fixation
on a positive proportion of the actual solutions.
* In the product model condition on the local variables and
all but one independent $n_i$. Uniqueness gives a residual atom
of mass at least $\delta/2$ in each slot. Prescribe each lift
on the actual image at $p\ne\ell$, where it has at most $p-1$
values. When $p=\ell$ take the product of the bounded torsion
factor and the procyclic quotient modulo $\ell^m$. This permits
lifting the two parts independently even if their images intersect,
as the current text specifies. The number of lifted values there
is at most the torsion size times $\ell^m$.
* In bounding $m$, truncate only the $\ell$-adic valuations
and prescribe those valuations and the bounded torsion
coordinates. The number of choices is bounded independently
of $m$ and of the initial atom lower bound. Averaging over the
remaining independent variables yields one choice for which
the successful set of $\ell$-adic pairs has Haar measure bounded
below by a constant depending only on the fixed parameters.
For a pair of distinct products of forms their ratio is a
nonconstant rational function by pairwise nonproportionality.
Each level set is Haar null, as a proper polynomial zero set.
After removing powers and torsion, the projection of a nonzero
$\ell$-adic number to the procyclic coordinate has countable
fibres. Thus the largest atom modulo $\ell^b$ tends to zero
by compactness, and conditioning on any of the surviving sets
costs at most the reciprocal common lower bound.
* For different permutations fix all the samples except
one whose permutation entries differ. The preceding estimate
bounds the probability of equality of their exponent sums
modulo $\ell^b$. A single fixed $b$ makes the union over the
at most $\binom{24}2$ pairs have probability less than one.
The determinant thus remains nonzero modulo
$X^{\ell^b}-1=(X-1)^{\ell^b}$, including in characteristic two.
Factor the determinant as $(X-1)^e Q(X)$ with $e<\ell^b$ and
$Q(1)\ne0$. In the module $Q(g)$ acts invertibly. The adjugate
identity therefore forces $(g-1)^{\ell^b}=g^{\ell^b}-1$ to
kill all the leg vectors, contrary to the order of its image
if $m>b$. This bounds the number of lifted values uniformly.
Truncating all remaining fixed valuations on $[2N]$ leaves
at least $\delta/4$ of the residual atom and gives a uniform
positive atom for each original map.
* For the final crossing, if the first index $k_N$ with
$a_N(k_N)<c_*/2$ exists along a subsequence, take a further
subsequence on which this mass converges. A positive limit
contradicts the first claim, and zero contradicts the second
since $a_N(k_N-1)\ge c_*/2$. The preserved distinctions
allow the fixed-atom lemma for the original orbit maps. Their
joint finite-value property follows by intersecting inverse
images of the finite subgroups, with only the union of the
exceptional prime sets. Any one solution expresses $v_3$ via
the two legs, so its orbit factors through their joint orbit.
This gives exactly the full conclusion needed in §14.


## §14, joint descent in the two characteristics

* The retained ordinary weighted lemma applies to homomorphic
principal units in every local algebra over the relevant prime
field and every module. Indeed multiplying the equation there
by the denominator value gives exactly the homogeneous relation
of the first principal-unit theorem. Its finite-value conclusion
on ordinary triangles and the unchanged weighted concentration
lemma are the inputs to the retained ordinary weighted lemma.
The new proposition only needs finiteness of the first orbit.
Its weighted hypothesis remains the full original solution
event until an explicit finite pigeonholing is made.
* Fix one solution and let $\Gamma_i,C,C'$ be as in lines
26–44. The relation places $c_2(y)$ in $C$ for the specified
generators $y$, and $c_i(st)=c_i(s)+s c_i(t)$ also handles
inverses. Every $B'\cap\Gamma_i$ is finitely generated as a
subgroup of a finitely generated abelian group. Thus $C'$ is
finitely generated. On $C/C'$ the identity
$(b-1)c_1(t)=(t-1)c_1(b)$ proves triviality of $B'$.
Each $c_i$ descends on $\Lambda_i$ since changing a representative
by $B'\cap\Gamma_i$ changes the value by an element of $C'$.
* A group-ring element over $\Lambda$ of nonzero augmentation
acts on $C/C'$ invertibly. Any lifts to $\Gamma$ give a scalar
in $R$ of that residue, and its inverse preserves both submodules.
Hence localization of the action is justified without needing an
embedding of the quotient group into $R^\times$. On the subgroup
ring the augmentation ideal has basis $[t]-1$ for $t\ne1$.
Its prescribed map into $C/C'$ is linear over this ring since
$[s]([t]-1)=([st]-1)-([s]-1)$, precisely the cocycle identity.
Flatness extends it to the ideal generated in the localized
group ring. The two graph relations involve separate free
summands, so their sum intersects $C/C'$ trivially.
* In this enlarged module the relation on $e_1,e_2$ follows by
substitution. The corrected monomial map is an ordinary
homomorphism because one can lift the homomorphism modulo $B$
on the free prime generators of $D$ into $\Gamma/B'$. The
discrepancy is in the finite subgroup $B/B'$. Pigeonhole the
two corrections on a positive weighted-frequency subset and use
ordinary weighted finiteness on the corrected first vector.
Multiplying back by the fixed unit and restoring the finite
corrections gives finiteness of the entire first orbit of $e_1$,
and hence of $c_1(g(D))$ modulo $C'$ by the retained embedding.
* The uniformity over $B'$ needs a separate step. In the
original module modulo $C'$ the original first orbit takes
finitely many values, so on the original solution event so
does the second orbit. Each second value determines the first.
Take the two quotients of $\Gamma$ by the respective orbit
stabilizers on this module, with $f=g$ and the second map also
$g$ in the finite-defect atom lemma. The constant there depends
only on these two original maps and the probability uses the
whole original event. It is independent of the cardinality of
the finite list in the second slot and of $B'$. Thus the first
orbit is uniformly bounded as asserted.
* In characteristic zero choose $B'=B$. The corrected first
orbit is already a singleton by the unit geometric sums,
and the classes of $g(D)$ generate $\Lambda$. Hence $C=C'$,
so $C$ is finitely generated. If nonzero, some $c_1(t)$
survives modulo $\mathfrak m C$ by Nakayama. A rational linear
functional nonzero on such a class gives the two additive maps
after reduction, the second initially defined on $\Gamma_2$.
Extend by divisibility to $\Gamma$. The first additive
finite-defect test applies to the compositions with $g$ and
gives the required finite image of the first composition.
* In characteristic $\ell$ the subgroups $B_n=B^{\ell^n}$ have
finite index. A finite list of distinct first-orbit values
modulo $J=\bigcap C_n$ stays distinct at some single stage,
so the uniform assertion gives finiteness modulo $J$.
Positive torsion-free rank of the resulting orbit quotient
gives a nonzero functional to $\mathbb Q$ by tensoring with
$\mathbb Q$. Otherwise the image of $B$ there is a finitely
generated torsion group, with only $\ell$-primary torsion by
the unit geometric sums. Eventually $B_n$ acts trivially on
$z_1$ modulo $J$, hence also on $C/J$ by the cocycle identity.
If $b^{\ell^{n+1}}\in\Gamma_2$ for $b\in B$ and $n$ is
sufficiently large, already $b^{\ell^n}\in\Gamma_2$, since the
$\ell$-primary torsion of $B/(B\cap\Gamma_2)$ has bounded
exponent. This proves the required equality of intersections
with powers. Every next-stage generator now lies in
$J\cap\mathfrak m C_n$. Thus $C_{n+1}=J$ eventually and
$J=\mathfrak m J$. Nakayama applies at this stabilized finite
stage. No separability assumption is involved.
* In part 2 normalize $b_3=1$. The residue equality follows
because the weighted solution event has positive upper
triangular density, while each fixed slope has density zero.
The defect ideal $I$ is finitely generated by the differences
for generators of $B$. Modulo $I$ use the residue-field lifting
corollary with $\lambda(q)=q^2 g(q)$ and $x_i=b_i g(P_i)$.
The equal residues and the ratio equation give exactly its
hypotheses. Equality of the three $x_i$ there yields the two
displayed ratio identities. The first forces the principal-unit
homomorphism modulo $I$ to have finite image by the atom lemma,
hence to be trivial. This also places the coefficient differences
in $I$. If $I\ne0$, choose a rational functional nonzero on
one of the surviving $b-1$ with $b\in B$ in $I/\mathfrak m I$.
An arbitrary nonzero rational functional could vanish on all
these generators if the residue field is larger than $\mathbb Q$.
The current revision specifies the required choice. Subtracting
one gives an additive map since $I^2\subset\mathfrak m I$.
The second additive test applies after reduction and gives
the finite-image assertion.
* In all remaining cases $L(B)\ne0$ because otherwise
$L\circ g$ would be an ordinary finite-image homomorphism to
$\mathbb Q$, hence zero on the generators of $\Gamma$.
There is a common denominator $d$ for
$L(g(q))/L(b)$ because its values form a finite rational set.
The monic extension followed by localization at
$(\mathfrak m,a-1)$ is flat and local, hence faithfully flat.
The point exists by reduction modulo $\mathfrak m$.
Injectivity on each module follows by applying flatness to its
cyclic submodules, whose nonzero elements survive by locality.
Defining the new homomorphism by $L(x^d)/d$ works even when
an inseparable root has been adjoined, since every $d$th power
in the enlarged group is in $\Gamma$. The adjusted defects
form a finite set in $\langle B,a\rangle\cap\ker L$, a group
of strictly smaller rank. Fixing both corrections preserves
positive weighted frequency and only multiplies the two vectors
or two coefficients by fixed units. The induction hypothesis
applies over the new local algebra. Reinstating all finitely
many powers and using the injectivity just checked proves the
original finiteness statement, including the rank-zero case.
* This is compatible with the global conclusion in the 65-page
version. The localization with finite residue image uses part 1
regardless of characteristic. The infinite-residue square case
uses part 2 only in characteristic zero. The former separate
positive-characteristic lemma has no further caller in the source.


## The 68-page alternative, slopes-fields.tex

The two sensors files have the same proof outside the group
configuration input. The alternate proof replaces that input by
a lemma on fields indexed by the rational lines. All later slope
and degree computations are unchanged.

### 9–105, disjointness and the maximal subfields

* With finite transcendence degrees and an algebraically closed
base, the stipulated independence of the algebraically closed
fields gives linear disjointness. One can check this on finitely
generated subfields: the product of their irreducible varieties
is irreducible over the algebraically closed field and the joint
locus has full product dimension.
* For the field-intersection identity take $z$ on the left and
write it as a rational expression in finite tuples
$x\subset L_{AC}$ and $y\subset L_{BC}$. Only a finite tuple
$c\subset C$ occurs in equations exhibiting algebraicity of
these tuples over $AC$ and $BC$. Over $L_{AB}$ the locus of $c$
is still its old locus by independence. The joint locus with
$x,y$ projects dominantly there. The conditions that the
expression denominator and the cleared leading coefficients
are nonzero form a nonempty open, whose projection contains
a nonempty open by constructibility. The original $k$-points
are dense even after extension of coefficients by expanding
in a finite $k$-basis of the involved coefficients. A $k$-value
of $c$ in this open lifts to a point over the algebraically closed
$L_{AB}$. The chosen expression still gives $z$, while the
specialized tuples are algebraic over $A,B$ respectively and
therefore belong to them. This proves the claimed intersection.
The compositum $AB$ is perfect since $A,B$ are, so $L_{AB}/AB$
is Galois and the trivial intersection gives linear disjointness.
* Taking indices $w,u-w,v-w$ in this identity gives the inclusion
$P_u\subset A_wA_{u-w}$. Interchanging $w,v$ and, for coplanar
alternatives, inserting one common auxiliary direction gives
independence of the choice. Replacing $u,v$ together by rational
multiples with the same factor proves that $P_u$ depends only
on its rational line. Intersections of perfect fields are
perfect here by uniqueness of their characteristic roots.
* An automorphism of $A_{u,v}$ over $A_v A_{u-v}$ extends to
fix the other two indicated plane fields by the disjointness
identity with $v,u-v,v+w$. After extension to the ambient
algebraic closure it fixes $A_w$ and $A_{u+w}$, hence preserves
their closed compositum $A_{u,w}$. The intersection of this
plane with $A_{u,v}$ is $A_u$, which it therefore preserves.
Every element of $A_u$ has finite orbit since $A_{u,v}$ is
algebraic over $A_v A_{u-v}$. Its orbit polynomial has coefficients
in $A_u$ fixed by this whole Galois group, thus in $P_u$.
In particular $A_u/P_u$ is Galois.
* For $u=v+s$ take $z\in P_u\subset A_v A_s$ and an
automorphism of $A_v/P_v$. Galois disjointness from
$A_w A_{v-w}$ over $P_v$ extends the automorphism to fix that
compositum, hence to its indicated ambient plane closure.
The two plane closures $A_{v,w}$ and $A_{v-w,s}$ are independent
over $A_{v-w}$ by their ranks and have algebraically closed base.
Thus the extension can fix $A_{v-w,s}$ as well. It fixes $A_w$
and $A_{u-w}$, so it fixes $z$. This holds for every such
automorphism and proves $z\in P_v A_s$, and reversing $v,s$
gives $z\in A_v P_s$. The displayed tensor identity localizes
to an injection $A'B\otimes_{A'B'}AB'\to AB$: it localizes
a domain embedded in $AB$ and all denominators are nonzero.
Therefore the intersection here is exactly $P_v P_s$.
Applying this result to each orientation of the indices proves
the pairwise recovery assertions.

### 107–152, identification by independent constants

* The point notation works with arbitrarily many field elements
because each rational expression uses only finitely many. Every
pair of independent input embeddings extends uniquely on their
compositum by disjointness. The image of the third subfield
is independent from each of the two inputs by the original
ranks and full rank of $P_u$. Recovery is by the equalities of
the three pairwise composita. Both products giving the full
three-point output restrict the same original embedding of
$P_1 P_2 P_3$.
* After adjoining the independent constants, the point
$x_I*c_{I^c}$ and $x_I$ generate the same field over those
constants by the recovery assertion. Thus the output remains
generic over the enlarged base and the identifications are
invertible. For distinct $i,j,k$ the identified copy of
$x_j*c_k$ is $(x_j*c_k)*c_i=x_j*c_{ik}$, so the two operations
compared in the displayed equation genuinely have the same
second argument. Their reverses agree in the other orientation.
With three singleton-complement operations pairwise reversed,
all are equal and symmetric. Applying the three-point identity
under these identifications then proves associativity on three
independent generics.

### 154–224, descent to a finite-type variety

* The coefficient field of the chosen finite expressions in
the first variable is finitely generated. Every intermediate
subfield $E$ is also finitely generated over $k$. To see this,
extend a transcendence basis of $E/k$ to a basis of the larger
finitely generated field, whose degree over that rational
function field is finite. Adjoining the complementary independent
variables to $E$ leaves its algebraic degree over the first
rational function field unchanged. This gives finite degree
for $E$ itself.
* The linear system in lines 165–178 has finitely many unknowns.
A finite subsystem has the same kernel, so a nonzero solution over
the large first field gives a nonzero solution over its subfield
$E_x$. If every denominator coefficient vanished, the numerator
combination would vanish at the dense set of admissible coefficient
points. Independence of the basis over the first field then
forces all numerator coefficients zero as well. The same density,
using cross multiplication, proves the resulting rational identity.
Thus $f(x+y)\in E_xP_y$. Since $x+y$ is independent of $y$, this
also forces the full transcendence degree of $E$.
* Conversely an $E_x$-basis of the first-variable coefficients
remains independent over $E_xP_y$ by disjointness. The identities
of numerator and denominator components after cross multiplication
persist at every admissible specialization of the original
presentation. At least one denominator component survives, so
the resulting quotient belongs to $E_x$. Applying this with
first field $P_xP_z$ and subfield $E_xP_z$ on the left-hand
bracketing of the triple identity gives $h(x+z)\in E_xP_z$
for every generator, and hence all $h\in E$. Admissibility is
preserved because $x+z$ is generic. Intersecting with the reverse
assertion gives $E_x E_z$ by the previous tensor formula.
* The joint field $E_xE_y$ is a finite extension of
$E_{x+y}E_y$ of some degree $d$, by equal transcendence degrees
and finite generation. Adding $E_z$ preserves this degree
because $z$ is independent of $x,y$. The degree for the next
translation is also $d$ because $y$ is independent of $x+y,z$.
For a single translation by $y+z$, adjoining $E_yE_z$ over
$E_{y+z}$ preserves the degree by independence of $x$ from
$(y,z)$ and localization of the tensor identity. Associativity
therefore gives $d^2=d$ counting inseparable degrees, so $d=1$.
Symmetry gives the other inverse pair projection.
* [Edixhoven–Romagny, Definition 2.1 and Theorem 2.11](https://imag.umontpellier.fr/~romagny/articles/artin_birational_law.pdf#page=4)
require open pair projections, dense sections at every fixed
coordinate and associativity throughout the joint domain.
The three birational projections give open immersions on a common
dense open of the graph. Intersect the six nonempty open coordinate
projections of the pair images in the variety. For each fixed
point there the other two coordinates correspond isomorphically
on their open sections. Restricting those two coordinates to
the same new open thus leaves nonempty dense sections. The
joint domain of both compositions is open in an irreducible
product. Separatedness extends the generic associativity identity
over that domain. The theorem gives a reduced separated group
of finite type with the variety as a dense open. Irreducibility
gives connectedness and generic symmetry gives commutativity.
Each original line field is the algebraic closure of the
corresponding full-rank subfield. This recovers precisely the
basis and pair-sum identifications used in the common slope proof.


## Optional elementary reverse-degree estimate

The compactness observation in sensors-compact lines 125–135 is
sound. It can also be given the following explicit finite proof.
Write $A=K[Y,U]$ and for each $y_i$ take a witness
$\sum_{j=0}^{d_i} a_{ij}(U)y_i^j=0$ with $1\le d_i\le D$
and nonzero leading coefficient $a_i(U)$. Every $a_{ij}$ has
degree at most $D$. For $m\ge0$ one can express $a_i^m y_i^m$
in powers $y_i^j$ with $j<d_i$ and coefficients of $U$-degree
at most $mD$. Indeed for $m\ge d_i$ use the relation and reduce
each $(a_i y_i)^{m-d_i+j}$ by induction, multiplying it by
$-a_i^{d_i-j-1} a_{ij}$.

Consequently, multiplication by the nonzero
$\prod_i a_i^n$ places the total-degree-at-most-$n$ part of
$A$ in the span of $Y^\beta U^\gamma$ with
$\beta_i<d_i$ and $|\gamma|\le(rD+1)n$. Its dimension is at most
$D^r\binom{(rD+1)n+r}r$. For any $m$ elements of $A$ of degree at
most $s$ independent over $K(Y)$, the products with $Y^\alpha$,
$|\alpha|\le n-s$, are independent over $K$, giving the lower
bound $m\binom{n-s+r}r$. Letting $n$ tend to infinity and
clearing common denominators of a field basis yields
\[
                  [K(Y,U):K(Y)]\le D^r(rD+1)^r .
\]
The forward degree bound is $D^r$. The proof works in every
characteristic without separability assumptions.

## Status

I found no remaining logical error in these replacements in the
versions identified above. The two points that needed care during
the review were choosing the lift on a product of the two local
unit factors and choosing a rational functional detecting one
actual defect generator. Both are specified in the reviewed
versions. The calculations here verify uses of the cited results,
without independently proving those external theorems.

