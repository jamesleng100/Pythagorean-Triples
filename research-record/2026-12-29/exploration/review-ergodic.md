# Review of the additional short ergodic passages

I inlined ergodic-weights, ergodic-least, ergodic-cross-reference,
ergodic-sating and ergodic-box into my 65-page build. The result
in /tmp/review-erg.tex and /tmp/review-erg.pdf has 63 pages,
131 distinct labels and no missing references or final warnings.
The SHA-256 prefixes of the five replacements in the above order
are 383b03579146, 26b7ee240f86, 1818641e146f, 6c35ed351f78,
20b30aafd3a8. I also checked the separate illustrative examples
ergodic-necessity.tex, version e234df4d7d69. The following notes
cover both the replacement proofs and their interfaces with
the rest of the short argument.

## Jointly averaging the two ratios

* For an aperiodic character the retained scalar result applies
on each fixed grid and the sector approximation handles the
weight. For a pretentious character the first model vanishes
in average unless the phase is exactly an Archimedean character,
by summing at any single discrepant prime in $q_1$. On an exact
Archimedean character the common drift is zero, and the sector
variable is asymptotically uniform with the given weight.
The displayed integral then handles every nonzero frequency.
For the second model, outside the eventually exact subgroup
there is a discrepant prime beyond each sufficiently large fixed
$r$. The $K$-limit of the geometric sum kills that character.
On the eventual exact subgroup the common drift and discrepancy
both vanish for sufficiently large $r$, and the Archimedean factor
tends uniformly to one. Each scalar test is bounded, so the
successive reverse Fatou argument gives the two strong limits.
* The conditional variances of the first ratio over $q_2$ and
the second ratio over $(q_1,m,n)$ are bounded by the squared
distances to the corresponding models. The second model needs
the replacement of $R_2^{it}$ by one, which is harmless in the
last limit. The common drift depends on $N,Y$, independently of
the sampled grid data, as already proved. Use the spectral theorem
for the two bounded pretentious tests and successive reverse Fatou.
The first new random vector now depends only on $q_1,m,n$ and
the second only on $q_2$. Thus the product average splits.
Cauchy–Schwarz against the bounded third test controls both
replacements. The resulting integral with $W$ is the one with
$W_{\mathcal F}$ since the invariant factor lies in $\mathcal F$.

## Least factor and preservation

* The approximation property over $U$ defines a factor.
For multiplication use the uniform supremum bound on the first
approximation when choosing the second approximation precision.
Any bounded $U$-test is included using the constant function as
one generator. The algebra is conjugation closed and closed
under bounded monotone limits by continuity in $L^2$.
* On the relative square the squared norm of the average of
$T_r(f\otimes\bar f)$ is precisely the independent double
average in (M2) with $g=\bar f$. Pair it with
$F_N\otimes\bar F_N$ using the inner product linear in the
first argument, equivalently integrate against
$\bar F_N\otimes F_N$. The bound (leastcauchy) is uniform in
the $N$-dependent bounded test. Cauchy–Schwarz after conditioning
on $U$ then controls every term with bounded $b_{N,r,a}$.
This proves the first implication of the equivalence.
* For the next implication take a bounded pretentious test $K$
on the relative square. By the cell lemma its ratio translates
are approximated by finitely many representatives, selected
from the actual translates because the within-cell variance
equals half the mean squared difference of two independent
samples there. An $L^2$ approximation of $K$ by finitely many
bounded product tests stays that accurate under every actual
translate. Integrating those approximants against $T_rV$ on
the second fibre variable gives bounded coefficients on $U$
and finitely many bounded first-variable functions depending
on $N$. The spanning property of a countable family of $V$
on almost every fibre now makes $K$ constant in the first
variable on that fibre product. Reverse the two coordinates
for constancy in the other. This applies to all bounded tests
of the pretentious factor, dense in its full $L^2$ space.
* The converse and (M1) follow from orthogonality of
$f\otimes\bar f$ to $U$ and the scalar cancellation. In
particular the relative-square spectral condition used on
components is exactly vanishing of the pretentious spectral
mass of every test centered over $U$ there. It passes to
almost every component via a countable bounded generating
algebra and Fourier coefficient identities. This proves the
assertion without needing measurable choices of outer ultralimits.
* A test approximable over the intersection of all admissible
bases is approximable over every one. The equivalence therefore
gives the asserted least base. For functoriality apply the
same argument to a test of the old system approximable over
its intersection with the new least base, then pull up to the
new system. The old $\mathcal H$ is always contained even in
the least base over the trivial factor: the cell argument for
a single-coset test gives the approximation with the scalar
phases in its coefficients. This gives the identification
used in the independence argument.
* A maximal subfactor of $Y$ preserving the conditional law of
$x$ exists by the displayed successive supremum construction,
since the increasing join still preserves the law by martingale
convergence. For any old $X$-test of the second kind its two-test
conditional correlations over that maximal factor are precisely
the original correlations over $B$. The relative-square
Cauchy–Schwarz calculation in the joint system therefore applies.
For tests of the first kind orthogonality holds on all of $Y$.
Thus the factor of approximable $Y$-tests over the maximal base
still preserves the law. This proves the stated stronger
preservation and the original version as a special case.
* The stability assertion for relatively independent copies
needs only product tests, each term centered in one slot.
Conditional expectations of the correlations factor. The
new (M1) gives product pair laws over the whole array of bases
by the usual fixed-grid comparison. Preservation applies to
the pair system over its own two bases and the larger array
of bases. In the independence proposition the centered
$\mathcal H(Z)$-test projects to a centered $\mathcal H(X)$-test
by spectral intertwining, hence to zero by testing against that
projection and using the weighted formula. The complementary
bounded tests give (M2) by spectral convolution on $Z\times Z$.
These are exactly the two classes needed for preservation.
The transport application later in the paper checks (M2)
directly and so also has all the new hypotheses.


## The four-field construction and the crossing

* The narrower category of objects and extensions is closed
under composition. On the inverse limit conditional laws persist
by martingale convergence. For an old centered test its pulled-back
conditional correlations remain exactly the old ones because
the product of its translates with a second old test is an old
test. Centering an arbitrary approximating test over its old
base maintains convergence for a target centered over the limit
base by conditional contraction. This proves (M2) at the inverse
limit. The joining functor projects to each old stage, and
coordinate generation still gives density of old tests. Thus
the norm-supremum construction for the four fields has all
the required closure properties.
* Sating for $\mathcal Q_*$ follows from any one of the three
enlarged two-coordinate fields. The old conditional expectation
there is a function of the old parameter and the two old states.
Given the new parameter their law is still the old conditional
product law, by stability on the new system followed by the
specified law of old state over the new base. Integrating over
these states gives the old conditional expectation onto the old
parameter. A single-slot expectation is automatic: for a cylinder
of old tests and one new test at that slot, condition each
actual translate on the old system. The new test is replaced by
its old projection translated at the same time. The resulting
equality passes to the joining by the definition on measurable
product tests.
* Each inner ergodic component projects to the old system with
the prescribed measure by ergodicity. With base $V_d$ it is
an allowed extension, by the unchanged conditionals over this
base and the relative-square spectral test. On adjoining another
state $y_b$ the old projected state retains its conditional law by
the pair law. Taking the least enlargement preserves this law
and restores (M2), so the second extension also belongs to the
narrowed category. Its joining parameter contains the old
parameter field $E$ and the whole row $b$.
* The four matrix assertions now follow. For item 3, sating
at row $a$ says its conditional law given $E$ and the two
columns depends only on $E$ through $p_a$ and on the columns
through their shared cells. Conditioning the two independent
columns on those cells separately therefore gives their law
given $E$ and the whole row. Item 4 uses the enlarged parameter
field for the other row and then conditions down. The single
column posterior uses only single-slot sating. For the first
two columns the unconditioned product law follows on the ergodic
inner component by the weighted formula with the third test one.
Sating at the two slots gives the product posterior given the
two shared states. Each parameter kernel depends on its shared
state only through the base, so the posterior remains product
after conditioning down to the row parameter. This last
argument is repeated in §7 of the unchanged standalone source.
One occurrence can be omitted.
* I compared the shorter crossing proof against [OpenAI, Rokhlin's
multiple-mixing problem, §4](https://github.com/openai/math/blob/main/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf).
The three hypotheses at page 15 for singleton groups are exactly
the stated ones. They are imposed for every ordering within
each axis. No interchange of axes is used. Lemma 4.3 gives the
two rectangle identities, Lemma 4.4 the intertwining and commutation
and Lemma 4.7 the common exact-line span for the three-cell laws.
These are pointwise conditional-law facts. The measure of any
other parameters in the source theorem is immaterial. The
explicit intertwining conclusion is needed in §7 of the standalone
argument and is included in this excerpt.

## The finite obstruction and the two examples

* The new selection uses a positive-measure fibre set with
simultaneously small coefficient tails. On a further subset the
finite coefficient vectors are close, and one fixed phase box
is visited with positive conditional probability. The latter
follows by a finite measurable cover, also when the list is empty.
Given a typical parameter of the proposed obstruction event, the
two participating states have product law on those fibres. Their
simultaneous visit has strictly positive probability. No uniform
lower bound on that probability is required.
* Exact lines are closed under conjugation. Expanding the
second slot in conjugate representatives, the terms of the two
tails cost at most $2\epsilon$ uniformly by uniqueness of matching
and Bessel. In the absence of an off-diagonal match the remaining
terms are precisely the diagonal terms indicated. On the event
that both states visit the common box, these phase products,
which are functions of the third state, are within $\epsilon$
of one. The further cost from replacing the second coefficient
vector by the first is at most $\epsilon$. Thus the conditional
probabilities for all prescribed colours exceed
$\delta^2-4\epsilon>0$ simultaneously on a positive-measure
event. The contradiction with the actual colour of the third
state follows. This proof permits arbitrary initial ordering
and phases as required later in the transport argument.
* In the folded example, the first two pair constraints on a
density yield $D(s,t)+D(s,-t)=2$ and
$D(s,t)+D(s,-2s-t)=2$. Their combination gives invariance
under $t\mapsto t+2s$. Almost every such rotation is ergodic
by the countable dual and surjectivity of each nontrivial
character. Hence the density is one. Conditioning on parameter
events of positive mass gives bounded densities, so a countable
determining class suffices to prove the asserted extremality.
Even phases with unit triple integral must be even characters
up to constants, hence constant. The real-part test gives $1/4$
as stated. The trivial-base (M2) estimate passes to this quotient.
* In the sign-twisted example, the sign of the first ratio
tends to a fair sign independently of the limiting two Haar
states by the fixed-slope test for each of its values and the
prime-two exponent distribution. The other two signs are one
on the prescribed grids. The invariant sign is determined by
the signed triple almost surely, since $2s=0$ is Haar null.
It makes any pair determine the missing state. In the proposed
extension the projected state is conditionally Haar given the
sign. The finite sign rotation is ergodic and the relative
(M2) estimate follows by the character test, term by term
over that finite base. The first two extended signs give the
old invariant sign, which is independent of the old first
two states. Thus failure of the additional two-slot identity
is genuine.

I found no mathematical obstruction in these five passages
or the two examples. If they replace the longer sections, the
remaining references to the tower in the section title and
the transport argument can use the least factor terminology.


## The lower bound for the fibres of a cover

I checked the separate ergodic-cover.tex as well.

* At any one typical parameter the countable groups of exact
lines are isomorphic via matching. In each slot the extension by
constant phases splits because the circle is divisible, hence
injective among abelian groups. There are countably many chosen
representatives, so their identities hold pointwise off one null
set. Their evaluation has Haar law on the dual by orthogonality.
The products of the three representatives give a character
of the line group, hence a fixed point of the dual. Translating
and negating the third parameter absorbs these constants.
The inverse formula on product tests gives exactly the model
with three independent conditional samples at $g,h,g+h$.
* Resampling the third state twice independently at $g+h$ leaves
the first state independent of the pair of third samples since
$g$ is independent of $g+h$. If the two quotient values differ,
the two signed sums must be distinct up to sign. Adding or
subtracting representatives and halving leaves only the displayed
finite set of first possibilities. Independence and nonatomicity
exclude the event. In any of the three orders this proves that
the downstairs coordinate is a function of its own parameter.
* For fixed typical $r$, compare the two shifted triples with
the same output parameter $g+h+r$ to obtain intersection of
the two sets $S_a,S_b$. The two triples with input pairs
$(g,k-g)$ and $(g+r,k-g)$ give intersection of $S_a,S_c$
with independent $g,k$. In a finite random set only countably
many values have positive membership probability. Prescribing
two distinct values determines the original quotient coordinate
up to finitely many choices by halving. Thus each random set
contains at most one of the countable positive-probability
values almost surely. Independent random sets can intersect
outside these values only with probability zero, by conditioning
on either set. Their almost sure intersection therefore forces
a single deterministic common value. Nonzero is guaranteed for
almost every $r$ because $g$ and $g+r$ are independent when
$r$ too is Haar.
* Once the representatives give a common translation by $D$,
the comparison of two shifted expressions has form
$A+D+sB=e(A+tB+tD)$ for signs $s,e,t$. For almost all pairs
independence and nonatomicity force equality of coefficients
of $A,B$, since every nonzero multiplication map on the
solenoid is injective. Thus $e=1$ and $s=t$. The coefficient
of $D$ now forces $t=1$. Comparison with the unshifted signed
expression for $C$ gives $C=A+B$ by the same argument.
* Every nontrivial character of the product lift has a finite
set of nonzero input coordinates. Its level set is null under
Haar even after taking the union over all sign choices on those
coordinates. Thus it cannot be constant under a lift of the
prescribed quotient law. The absolute mean dichotomy for exact
relations makes it have zero mean, so the joint lift has Haar
law. Conditional on the quotient, the signs are independent
and fair. An atom of the underlying conditional state law
could only have mass at most any atom bound for its image under
this lift. This proves the claimed $2^{-|I|}$ bound. No measurable
selection of lifts in $p$ is required: the bound on conditional
atom sizes is itself measurable in $(u,x)$, for instance by
refining finite generating partitions and taking the decreasing
limit of their largest cell masses. The matching upper example
is the Haar product group with the advertised square action.
Its product-character tests give the sum law and (M2) for that
joining over the trivial base.

