# Review of universality and prime-power separation

30 December 2026, 12:24 UTC. This note covers commuting-sequences.tex
(Git blob e8eea3cdebe2ec4c50535a23b95af16ee7e75ce2) and Section 3
of cocycle-rigidity.tex (55125db7be96157b253d4d6fe86dca10c1508cbc).

## Common displacement and prime tails

I found no gap in the proposed realization. For a prime
$p\equiv3\bmod4$, the primitive pair has unit norm denominator.
The primitive local probability of a given one of the four
projective simple zeroes to depth $k$ is $1/((p+1)p^{k-1})$.
The two leg valuations have equal mean $2p/(p^2-1)$ and second
moment $O(1/p)$. Disjoint axis supports imply the required
independence of coordinates in each marginal. The two marginals
need no independence from one another.

For the primes above $N^{1/10}$, the positive valuations are
bounded in sum by the number of prime factors with multiplicity
of $mn(m^2-n^2)$ in that range, at most forty. Thus the cost
in $\ell^1$ tends to zero uniformly. For the middle primes,
the probability of a common factor or a squared factor on
one of the four lines is bounded by a summable tail plus
$o(1)$ by counting. The argument discards these events in
probability, so does not require moment bounds on them.

On their complement use the centred divisibility indicators
for each line. Their second moments are $O(1/p+p/N)$ and
the distinct-prime covariances are $O(pq/N)$ by the boundary
estimate on the triangle. After the coordinatewise square roots,
the first term in the $\ell^1$ estimate tends to zero with the
lower cutoff by dominated summation against $\eta_j$. The
boundary error is bounded by
\[
 N^{-1/2}\sum_{p\le N^{1/10}} p\|a_p\|_1=O(N^{-3/10}).
\]
The deterministic centring adjustment has summable size
$O(\|a_p\|_1/p^3)$ at a prime. These estimates suffice for the
bounded Lipschitz comparison and limiting tightness in $\ell^1$.

## Action and spectrum

The displacements of a block sum to the specified segment
exactly. The variance costs can be made arbitrarily small
independently by the divergent prime weight, with a summable
allocation on the repeatedly visited axis zero. A small
two-coefficient perturbation preserving the displacement can
choose an irrational ratio and maintain orientation and all
strict bounds. Each endpoint is reached by an integer scale.

Interpret suspension identities for the real Banach group
modulo null sets at each pair of parameters. The restricted
countable $D$-action has a common conull domain. The probability
of a nonzero carry somewhere is at most the $\ell^1$ norm, and
ordinary finite-dimensional translations converge strongly on
bounded cylinder functions. This gives strong continuity by
density. For ergodicity, integer shifts in the axes first remove
dependence on the signs and on the original jointly ergodic
action. Independent finite-coordinate real shifts then remove
the uniform coordinates.

The dense family in the unit sphere and the axis spectral laws
can be chosen before the prime assignment. Every finite joint
moment of the prime values in one axis agrees with that of the
corresponding real spectral parameter, by the definition of
the action. This identifies the marginal law on the entire
axis. No independence of spectral parameters on different axes
is needed. First Borel–Cantelli controls all but finitely many
axes by the chosen summable bounds. Each remaining contribution
is finite by the finite second-weighted sum on its axis.


## Cluster points and cancellation

The suspension compression is an average of Koopman operators
with total weight on nonzero exponents bounded by the displacement
norm. This proves simultaneous invertibility near the identity
on $L^2$ and $L^\infty$. The scalar autocorrelation of $b_*$
is the double average of a nonnegative triangular function
and therefore stays in $[0,1]$ after normalization. It is
continuous and tends to zero by the weak convergence of the
shifted centred signs.

Convergence of probability laws supplies strong convergence
on each fixed test after removal of the common displacement,
by compact exhaustion and finite-dimensional approximation.
The main term after compression vanishes in operator norm
on the high horizontal segments. The approximation error
only needs to vanish strongly. On the vertical segments
$I^*R_{e_j}=V_jI^*$ gives exact cancellation of $A$.
The path visits a mesh approaching each prescribed finite
height at every large index. Subsequence compactness gives
both inclusions in the stated radial cluster set.

For the third input the hypothesis on $V_j^*g$ gives the weak
convergence of the translated vector on vertical segments,
while the sign coordinate does so on horizontal segments.
The product of the two bounded translated tests is continuous
in $L^2$ of the states. Its laws are tight, and bounded weakly
null vectors pair uniformly to zero on fixed compact sets.
This proves scalar mean-square cancellation. The converse
uses the compressed single-leg formula and density.

## Integrated local rigidity

For the second transformation, the condition on $a-b$ allows
clearing $(b-a)/2$ by an integer prime to $p$. The valuation
of $(a+b)/2$ is exactly $-k$, also at $2$, by writing it as
$a+(b-a)/2$. The additive group generated by a rational number
of that valuation and the integers contains $1/p^k$.

For the balanced four points the formula
$b-d'=(c-a)(T-b)/(T-c)$ has positive real multiplier and
$p$-adic unit multiplier. The map $w$ has positive derivative
and preserves all the required $p$-adic distances. Its real
values may be negative, but only the positivity of the resulting
group elements is used. The extra factors in $P_c$ under $w$
cancel by the balance equality. The displayed cross ratio
follows also from $a-d'=(c-b)(T-a)/(T-c)$. Thus the fourth
point really changes under the map aligning the first three.
Local substitution through the nonconstant quotient and passage
to rational dilations near one recover invariance of the fixed
function under all of $D$.

For the final Chinese remainder argument, choosing $l$ close
multiplicatively to any fixed $d$ at the target prime and
to one at each remaining denominator prime is legitimate even
if $d$ has nonzero target valuation. The exact invariances on
the square hold on a common conull set by countability. The
relation $\Delta_l C_r(v(r))\to0$ in probability still follows
when $l$ depends on the sample, by preservation of probability
on the square. At the target prime only the fixed finite group
of order $p^k$ remains. The expression depends on $r$ through
its prescribed unit coset since $\Delta_d C_r=\Delta_r C_d$.
All such cosets have fixed positive density, giving exact
vanishing on every required one.

A deterministic phase difference under every time gives an
eigenfunction even without ergodicity. Its nontrivial eigenvalue
would force integral zero, so almost all sample phases are
exactly invariant along the chosen subsequence. Invariance
splits across the distinct prime-primary components by coprime
orders. Applying this to $r,hr$ in the smaller dilate proves
invariance on the full positive congruence group. One good
representative of the negative class suffices for the remaining
coset. This yields the integrated conclusion on every ergodic
component outside a common null set.

