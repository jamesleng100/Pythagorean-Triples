# Audit of the signed profiles theorem

30 December 2026, 10:05 UTC. The reviewed version of `signed-profiles.tex`
has 2164 lines, Git blob identifier `5c0b1876838fbc58fa49107da6139177183196b2`.
References [A], [M], [N], [P] and [S] correspond to the named manuscripts
at the versions cited there.

## Result

I found no new logical gap in this draft. The proof depends on earlier
research drafts, especially the conditional independence and invariant
function assertions of [S], Proposition 4.1. I checked their use and the
local prerequisites. This review does not constitute an external
verification of the whole sequence of manuscripts.

A substitute proof of the simultaneous unit lemma is in
`149-unit-redraw.tex`. It replaces the three subsections between
the introduction of Theorem 5.1 and the weighted ratio corollary. A
three-pass build with this substitution gave 20 pages without warnings.
The proof uses a local majority argument for real times and compact
units together. It treats dependence on different primes and dependence
at the same prime by one redraw. The quantitative finite-field bound in
the original citation is correct for constant targets, as stated in
[Kowalski, Theorem 6.6](https://people.math.ethz.ch/~kowalski/exponential-sums-elementary.pdf#page=85).
The new argument instead establishes the qualitative $o(p)$ bound for
all affine targets directly.

## Local spectral argument, Sections 1–3

1. On an ergodic component the base $W_0$ is pretentious with
   probability fibres. A single coset spectral subspace for a twist
   on the base is a module over the base by the circle test, initially
   for bounded finite-measure tests, then by exhaustion. Thus its
   spectral projection is a multiplication projection, necessarily
   zero or the identity by ergodicity. The criterion using two
   independent draws from the maximal spectral probability detects
   concentration in one coset by Fubini, even if the quotient by
   $\mathscr P$ has no standard Borel presentation.
2. The proof in [P], Section 3 applies to the current $W_0$ and the
   same return joining. At infinity the real conditional median
   transforms exactly under affine maps with positive scale. Varying
   only the real slope preserves finite-place data. The slope maps
   for $s,t$ have nonzero derivative off endpoints and yield a
   nonzero subtraction coefficient almost surely. Division by the
   coefficient and by $\lambda_\infty$ now has zero lattice error.
   The same invariant circle test therefore works for every real
   frequency. One uses a single fixed frequency before taking a
   component of the circle extension. No intersection of uncountably
   many componentwise conull sets is required.
3. The Polish topology on $\mathscr P$ gives the usual Borel structure.
   The primitive Dirichlet character and the exponent are unique by
   the prime number theorem in fixed progressions. Corrections at
   conductor primes are finite and depend on the discrete parameters.
   Borel choice of a coset representative on a conull set suffices
   because every argument is a sum of two members of a compact subset
   of measure greater than half. For the factor set $c$ the identity
   $u_a(\cdot+b)u_b=c(a,b)u_{a+b}$ gives exactly the stated abelian
   extension. Quotienting by the closed constant subgroup first gives
   a continuous graph by automatic continuity. The group of pairs
   is consequently closed in the semidirect product and projects
   openly. The integrated bounded distance plus base distance is
   right invariant under the specified multiplication.
4. The discrete quotient gives a cover with torsion kernel. A small
   local section is multiplicative on a sufficiently small subgroup
   at a prime. On the circle the generator of the monodromy has finite
   order $d$, so the pullback by degree $d$ splits. The residual
   extension admits a measurable section with relatively compact
   range by the nested finite-cover argument. Integrating the bounded
   real exponent gives the coboundary with the indicated sign. The
   Fourier estimate follows from the real part of
   $\sum_\gamma|\widehat f(\gamma)|^2\widehat f(\gamma)$. Agreement
   almost everywhere of two coset homomorphisms implies agreement
   everywhere. The real frequency after undoing the pullback is
   $g_0(\ell)+k_\ell/d$. The argument places no summability
   requirement on the selected values of $g$ at this stage.
5. A common reference may be taken on the direct integral and base
   simultaneously, by combining their finite maximal spectral measures
   in [A], Section 2. No point action on the direct integral is needed.
   Strong convergence gives convergence in the joint $L^2$ space by
   bounded convergence on the coupling. Replacing the two indicators
   costs their $L^1$ distance, equal to their squared $L^2$ distance.
   The Fourier transform of a compact ball in the local field is a
   subgroup indicator, and at infinity the symmetric interval transform
   tends to zero. Thus comparison to one large fixed reference index
   proves tightness on the moving finite windows. After changing
   variables, both legs have the same error $E_{q_N}$, by additivity.
   Tightness of $s,t$ and bounding the initial scale away from zero
   justify discarding arbitrarily little mass. Dropping the leg windows
   before Fubini gives the required concentration for the *unweighted*
   sample law. The conditional centre may vary with $N$.
6. The local concentration theorem, reviewed in note 148, removes
   the homomorphism at all sufficiently small frequencies. The new
   common-reference argument works on every subsequence and gives
   full-sequence tightness of the normalized difference. Products
   of twisted spaces on $X$ now give lines over the pretentious
   factor by the argument of [P], with a trivial initial coset.
   The groups contain open products on every finite list. Coordinate
   splitting by integer multiples and closure gives the claimed dual
   subgroup of $\mathbb Q/\mathbb Z$. Rational finite-place tuples
   meet all the cosets used by the factor.
7. For the common depths, a fixed frequency $\eta$ outside $B_p$ gives
   vanishing against slope and state rectangles by the two-circle
   realization. The last test carries twist $-\eta$ and has zero
   pretentious projection. The other two frequencies can be chosen
   to sum to $\eta$ exactly, so only the tight *difference* is needed.
   On height $h$ the integrality event tests the normalized argument
   by Haar averaging on $p^{2h}\mathbb Z_p$. Its intersection with
   $B_p$ has relative measure $\min(1,p^{2h+c_p})$. Finite displacement
   with positive conditional mass gives a positive uniform lower
   bound on these integrality probabilities eventually at that point.
   This forces nonnegative depths eventually. Ergodicity propagates
   the assertion because a rational shift changes finitely many
   depths. An independent Euler ratio gives height changes $-1$
   with independent probabilities comparable to $1/p$. Borel–Cantelli
   and measure preservation force sparsity of depths below two.

## Reference and unit transfers, Sections 4–5

* Decreasing the depths preserves admissibility and restricts the
  annihilator to pretentious twists. Fourier transform on $E_p$
  gives a pretentious direct integral, including when the depth
  is infinite. Strong limits and their inverses act by fibre
  translations because base multiplication operators converge
  strongly after exhaustion and the shifts commute with every
  vertical translation. Compact open cosets detect convergence of
  the translation coordinates locally in measure. The simultaneous
  construction is countable. For the formula
  $\lambda_p(S_aw)=a_p^2\lambda_p(w)$ one uses local convergence
  on rational ratio samples and then the finite-product description
  of ideles in [A], Section 2. Quotients of centred shifts having
  the same valuations use the same truncations, so the independent
  drift cancels.
* Comparing the canonical transfer with the original unit transfer
  at all rational times gives the invariant difference after division
  by the arrival normalizer. The quotient by eventual integrality is
  torsion-free because multiplication by any fixed integer is a unit
  off a finite set. For a fixed tuple, eventual integrality is invariant
  under rational times. This justifies passing from a positive state
  measure to a conull statement. Measurability of this subgroup is an
  integration test with an equivalent probability.
* The reference law with compactified displacement coordinates has
  dominated state marginals, independently of the slope law before
  restriction to good triples. A finite first-leg window pulls back to
  indicators converging in $L^2$, so localization in the reference state
  loses arbitrarily little mass. Division modulo a nonunit coefficient
  is avoided by recording the sum of the three arrival lattices in each
  local identity. In the resulting identity the reference translation
  has coefficient exactly one. At finite adelic displacement, a reference
  coordinate escaping every compact set would contradict that identity
  after truncation of valuations and of both leg translations. Thus all
  countably many reference coordinates are finite there. Restricting
  the reference law to finite coordinates still leaves the slope
  independent, and one retains a positive set satisfying the integrality
  equations. This independence is needed before changing slopes.
* In the original unit proof, draw the random set of two-unit places
  first, then rows and columns on its specified subsets. The slope
  marginals before conditioning have the original product law. This
  order justifies the use of the almost sure comparison identities
  after conditioning on a typical set of two-unit places, even though
  an individually fixed conditional law may be singular. A three-row
  failure at a large target prime has probability $O(p^{-2})$.
  The resulting two equations have a unit determinant. The triple
  product of independent ratio laws is absolutely continuous by
  the square-summable excess of the local $L^2$ norms. A subgroup
  containing a positive probability set of ratios therefore has
  positive Haar measure by taking three independent copies. The
  three favourable two-unit sets cover all but finitely many pairs
  of membership patterns by the same double-omission estimate.
* The majority correction for a fixed input is justified by Fubini
  against a fresh Haar input and convergence of the failure probability
  on the tail. The random partition then detects any dependence on
  another prime with a positive fixed probability. No uniform choice
  of the conull state sets over all partitions is needed. At the same
  prime the leading order of a nonzero local homomorphism gives a
  Fermat quotient modulo $p$. Multiplying by $s^2,t^2$ gives
  $-L_p(s^2)/2$ by the exact relation $s^2+t^2=1$. The distribution
  of the square is invariant under reflection at $1/2$, by the
  rational parametrization on the two-unit locus. The constant target
  estimate and reflection argument thus give a conditional success
  probability at most $1/2+o(1)$ at each nontrivial prime. Independent
  redraws suffice once the dependence on other primes is removed.
* In the alternative proof in note 149 the local majority argument
  handles the real subgroup by restricting to compact logarithmic
  intervals and using Haar density bounds on a larger interval.
  For any surviving homomorphism choose a nonzero source coordinate
  $\ell(p)$, with $\ell(p)=p$ preferred. In the other case
  $p\mid\ell(p)-1$ by the pro-$\ell(p)$ property of principal units.
  Individual probabilities of the two primes missing the two-unit
  set tend to zero, which suffices to get infinitely many retained
  pairs. Conditional on all redraws except at $p$ there is a local
  equation with arbitrary affine coefficients. If the same-prime
  homomorphism vanishes, one affine coefficient is zero with
  probability $O(1/p)$ on redrawing the chosen source. If it does
  not vanish, the finite logarithm with an arbitrary affine target
  has $o(p)$ roots by the multiplicity argument. This estimate uses
  fixed auxiliary degree before taking $p$ large. No independence
  among the equations at distinct targets is required.
* In the weighted ratio corollary the coupling has exact valuation
  $2\max(v_p(s),v_p(t))$ for the squared difference. Division by $s^2$
  gives the required weight up to a unit. The difference of the two
  translations is the leg-ratio translation at the second state.
  The good event has positive mass after coupling because a high-density
  cylinder was chosen first. Multiplying the transformed relation by
  the weight makes both coefficients integral, so the property is
  invariant at fixed slope and extends by ergodicity.

## Tail and corrected projections, Sections 6–11

* Off the height places a homogeneous nonzero conditional difference
  gives a height by a conditional lower median. At a fixed successful
  pair of slopes, the untruncated invariant domain projects onto the
  second state with a positive constant density by ergodicity. The
  finite window chosen to ensure positive probability is used only
  for selection. The resulting transfers descend and are unique.
  The positive slope sets for the two lists of places need not meet.
* For compact sets of ideles the randomized factorization through a
  fixed neighbourhood gives bounded marginal densities with respect
  to a finite Haar restriction. State windows can be enlarged uniformly
  by strong compactness of the shifts. This yields tightness of the
  transfers without requiring continuity of their adelic tails.
* In the valuation comparison, first fix the allowable discard
  parameter, then the head bound. The counting estimate for factors
  supported at small primes can depend on the head bound in its lower
  order error since the scale tends to infinity afterwards.
  The constants in the final marginal comparison are uniform in that
  bound. Linear pairs have the required joint domination by integer
  injections, while the two norms at distinct samples are independent.
  No joint independence of the valuation pieces is used.
* For the two auxiliary ratios the assigned mass at each nonzero
  endpoint is at most the mass of the Euler ratio law. The remaining
  equal-valuation law makes the individual marginal laws exact under
  the comparison model. The first possible failure of integrality
  for the original valuation piece and the chosen state is selected
  before drawing auxiliary slopes. Its common-pole probability is
  $O(1/P)$ above the chosen threshold $P$. This avoids a divergent
  bound from summing $1/p$ over all common poles. Subsequent
  compositions have at most one piece of nonzero valuation at each
  tail prime, and the compensating weight suffices in every summand.
* On adding a local auxiliary height the untwisted system is
  pretentious by Fourier analysis. The cell variance argument shows
  strong convergence of the twisted pretentious projections at
  frequency zero. On each component the good parameters form a
  measurable subgroup. Positive measure of components with Haar-null
  subgroup would contradict that strong convergence by Fubini. At
  a prime the deck translation increases the threshold by two.
  A finite threshold would thus induce a genuine height on the
  original base. This proves that every auxiliary twist is harmless,
  including products of finitely many of them.
* For the two independent samples, the smallest leg valuation at a
  prime is nonpositive. Multiplication by the square of the other
  leg clears the within-sample difference. The two selected leg
  residues then agree by the cross-sample estimate. The conditional
  variance comparison uses a squared window probability, so the
  final Cauchy–Schwarz bound avoids conditioning on a rare event
  without its correct normalization.
* The tail indicator becomes invariant locally at every rational time.
  The invariant-mark reduction uses [S], Proposition 4.1 on ergodic
  components, first for a single mark with both indices increasing.
  Componentwise estimates are dominated by the product of two
  component $L^2$ norms and one uniform bound. After replacing the
  mark by a bounded function of the third lower state, cancellation
  for a nontrivial moving coset is uniform in that multiplier. This
  follows by the cell approximation of the two moving translates
  in $L^2$ and the two-leg character estimate. Two pretentious
  moving inputs annihilate a centred third test exactly.
* In the compactified joining the tail indicator together with
  finiteness of every local coordinate characterizes finite adelic
  displacement by increasing compact bounds on the head. The
  infinite part cancels separately by [P], Section 2. Local Fourier
  inversion is applied to the actual samples, avoiding continuity
  of a character at the compactification point. On compact initial
  scale ranges the Fourier coefficients have an integrable common
  majorant. The approximation error involves only the normalized
  leg difference, and circle realizations use frequencies
  $\alpha,\eta-\alpha,-\eta$ with correct signs.
* In the optimized representative the increment of a real circle
  representative is rational in $\mathbb Z[1/p]$ because its
  class is a $p$-power torsion phase. Telescoping therefore gives an
  exact $\mathbb Q_p$ cocycle agreeing modulo the prescribed lattice.
  Twists from $\mathbb Z[1/p]$ are circle coboundaries and twists
  from $p^{-c_p}\mathbb Z_p$ remain pretentious. These groups
  generate $\mathbb Q_p$. Lattice correction cancels the change of
  adelic representative in the original three-input product. The
  claim on components follows by spectral projection at countably
  many rational parameters and the product rule for lower vectors.

## Additional examples checked

The optional corollary of `exploration/simplification-dec30/signed-optimized-lift.tex`
also works. For an underlying primitive Dirichlet character of order
prime to $p$, compatible $p$th roots are available in its finite cyclic
group and on the continuous and square-summable coordinates separately.
The compatible phases then specify shrinking cosets of
$p^{c_p+j}\mathbb Z_p$, giving one measurable cocycle. Finitely many
exceptional orders can be handled by lowering finitely many depths.

In `exploration/simplification-dec30/procyclic-full-sharp.tex`
the third moments of the product spectral law give a pretentious cube
of the quotient of two independent draws. Thus any pretentious quotient
has real exponent zero. The first moments and the almost sure convergence
of the centred weighted series exclude each Dirichlet character. The
height cylinder tests span the relevant modes. The proposed invariant
function argument on the reference box proves ergodicity, with the
notation for the square units understood as the subgroup of squares.
Uniform truncation of the translated reference sets follows from the
summable reciprocal box lengths. The correction identity for the chosen
second and third inputs gives the displayed pairing with $R_N F$.
The modulus ratios recover each height by summability and absence of
periods. After isolating one prime by an integer power, translates with
zero increment recover $u_pz_p$ and translates with increment $\pm1$
then recover $u_p,z_p$. Thus preserving this signed test upon projecting
its first input forces the entire corrected system. The affine
realization uses tight carries, and every nonaligned fixed label
triple imposes at most one real slope.
