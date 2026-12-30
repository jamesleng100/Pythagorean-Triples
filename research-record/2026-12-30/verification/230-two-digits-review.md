# Audit of the two-digit band argument

Verification worker, 30 December 2026, 15:20 UTC. This review
covers the nine drafts in the simplification directory in the order
u3, linear, rigid, restricted, replace, moments, projection, rational,
return, with the previous thin-prime sections as dependencies. I see
no substantive gap under those dependencies. The conclusion still
assumes a band of primes at which the two digits suffice.

## The cubic estimate

The product of the first \(k_1=\lfloor l/500\rfloor\) primes is
small enough to apply three shifts to the free row index in the
block trace. At fixed four products \(d_a\), the period from their
prime squares divides \(P^2\), where \(P=\prod d_a\). Balancing the
other primes among three groups costs at most a band prime in the
largest group. Thus \(v_i^2P^2/H\ll N^{-1/5}\) uniformly in the
relevant range. The periods of the groups are invertible modulo
\(P^2\). Each step removes its designated group with the
Cauchy–Schwarz inequality, with independent uniform increments
modulo \(P^2\). After discarding products with common prime divisors,
the Chinese remainder theorem gives exactly the product of cubic
norms. The costs of repeated primes, including coincidences between
the four products, admit a power saving since \(D/M=N^{o(1)}\).

The use of the three-factor estimate keeps the leading constant
absolute in \(l\). The normalized convolution density on the log
scale has supremum \(O(k_1^{-1/2})\). For its total variation, one
can add that even unimodality follows inductively by writing the
derivative as a difference of translates of the previous even
unimodal density. The total variation is therefore twice the
supremum. The absolute constants also use the bounded ratio
\(l/k_1\). The cubic Fourier integral over major arcs converges
through \(\sum_q\varphi(q)^{-2}<\infty\), and the minor arcs have
more than the required logarithmic saving by the bilinear argument
at the smaller scale. The modulus remains subpower in the original
grid size, while each bilinear variable has a fixed power lower
bound once \(l\) is fixed.

For the cofactor law at modulus \(Qd\), primitive conductors new
to \(Q\) contain a band prime. The cost of forcing that prime in
\(d\), in the \(W_{k_1}(d)/d\) measure, is \(O_l(N^{-1/(2l)})\).
The grouped product variable has at least \(N^{1/5}\) available
length, exceeding the fourth power of the largest conductor.
Consequently the loss to the large sieve in the coefficient bound
is polylogarithmic for each fixed \(l\). The unit restriction must
also be imposed for induced characters. The mass of product
coefficients to delete has the same power saving. Applying the
large sieve to the deleted coefficients separately at each fixed
\(d\) and then Cauchy–Schwarz to the two groups justifies this step.
The mod-four restriction changes the two possible principal terms
and doubles the weights, keeping the main constants absolute.


## Local rigidity

A high \(U^3\) norm on the odd cyclic group gives a quadratic
phase to squared error comparable with the deficiency. The
derivative frequencies pass the addition test with this same
order of error by orthogonality. Subtracting the quadratic reduces
the problem to the fourth moment of the Fourier coefficients of
the original function after correction. Reflection in \(p\sigma/2\)
forces the quadratic coefficient to vanish since nontrivial
quadratic sums have modulus at most \(p^{-1/2}\). In the odd-part
identity the two terms at \(p\sigma+m\) cancel, as do those at
\(p\sigma-m\). The remaining exponent is exactly \(J(m)/\sigma\).
After frequency correction the oddness of \(J\) forces the
majority residual value to be zero.

In the four-point calculation the weight sum and the inverse
difference sum at each vertex both vanish. In the frequency
equation only division by two in \(\mathbb Z/p^2\mathbb Z\)
is needed. The five arguments used in correction are nonconstant
rational functions with uniformly bounded fibres. The correction
commutes with dilations, and any exact solution supported on a
sufficiently small fraction must be zero by the bounded-fibre
property. The inherited symmetries exclude the modes \(2,p-3\).
For \(4\le k\le p-5\) the coefficients of degrees \(k,k-2\) are
isolated modulo \(p-1\). The two equations indeed force
\(k^2(k+1)/(k+2)=0\), impossible. Subtracting a constant lift and
dividing by \(p\) is valid for the homogeneous frequency identity.
For signs the corrected equation extends to the excluded points by
evenness. The two shears act transitively on nonzero vectors,
forcing square-class dependence. The restriction \(p=3\bmod 4\)
then leaves a constant sign.

## Averaging and the final slope

The cofactor replacement at few positions uses spacing of
rationals of denominator \(O(D^3)\). Its spacing cost \(O(D^6)\)
is permissible since \(D\le N^{3/200}\). Distinct exceptional
products force a prime dividing their symmetric difference into
one common denominator. Repeated prime cases can first be discarded
by the square-divisor estimate. The omission of zero residues in
the centred local function gives Fourier support at reduced
fractions. In second-digit replacement the baseline \(p^2\)
characters genuinely cancel in the four-corner trace since their
centred arguments are \((m-n)/2\). The distinguished second-digit
frequency is nonzero modulo \(p\). Conditioning on \(v\bmod p\)
and all other prime-square coordinates then leaves a full
\(p\)-point grid for that frequency. Extending the upper bound in
\(v\) to all units is legitimate after removing the bounded outer
weights because the spectral expression is nonnegative.

Odd moments of the error angles vanish after reflection, changing
only a negligible fixed point. Since any Taylor monomial touches
at most \(2M_0<k_1\) positions, the preceding two replacements with
rows one justify the moment calculation against the positive
measure. The independent cosh estimate has constants independent
of \(l\). During projection the increasing thresholds absorb all
costs from earlier truncations of first-residue Fourier expansions.
The estimate at the distinguished prime needs bounded total
squared Fourier mass even when the pointwise norm grows. Its
endpoint and repeated-prime terms still save powers after the
indicated \(N^{8\delta_i}\) loss. All candidate rational slopes
are distinct at each band prime. Two possible exceptional position
sets leave a common untouched baseline position, so at most one
slope needs a Taylor remainder on each tuple.


The common slope size bound uses a trace on grouped prime products
with positive product weights. The scalar phase does not depend
on the order of the primes, so the same weights count all allowed
orders. Each fourfold sum with additive twists can be replaced to
\(o_N(M^3\Lambda_Q^4)\) by the constant-density sum, using the
ordinary Fourier error at one position and the cubic integral for
the other three. The error is uniform under additive twists, so
detecting a congruence by normalized character orthogonality
causes no factor depending on its modulus. The two losses from
small differences cost \(O(\epsilon)\) of the normalized mass.
On the remaining set,
\[
 \big|(d_2+d_3)(d_1-d_2)(d_1-d_3)\big|
                       \gg_\gamma D^3/j^2.
\]
This yields \(|u_*|\ll_\gamma j^3\), with constants independent
of the number of prime positions. The denominator argument also
retains this uniformity since each prime power is bounded by a
constant depending only on the test strength, and there are only
finitely many prime powers below that bound.

In choosing the low-prime cell, the lower bound depends on the
slope bounds. The empty interval among the finitely many strength
thresholds is essential. It permits all cell bounds and error
tolerances to be chosen before \(l\), and then one can select the
active subset on a subsequence. The additional mod-four test
forces \(r=1\bmod4\) up to vanishing error in the independent
model. Signed weights enter only after controlling the discrepancy
between the common scalar phase and the low-prime correction against
the dominating positive measure. Thus the comparison uses the mass
of the chosen cell for that discrepancy as required.

