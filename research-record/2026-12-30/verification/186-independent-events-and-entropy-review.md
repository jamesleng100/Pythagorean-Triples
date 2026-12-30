# Review of exact independence, null spaces and entropy projections

30 December 2026, 12:38 UTC.

## A common balanced event

I checked the two indicator constructions in commuting-sequences.tex,
including the four-coordinate version in Git blob
8febb89fb8d6e67bc0f3c8e39a4428945b091e93. I found no additional gap.

For the first construction, reserve the finite lists in advance.
Strong continuity of the remaining action gives equicontinuity of
the finitely many correlation tests on any fixed compact set of
fluctuation parameters, uniformly in the centre, after truncating
the reserved valuations. This applies to the final event itself,
even though it uses threshold functions depending on the other
coordinates. The limiting local distributions may therefore be
integrated independently before restoring the original sample.

For $p\equiv3\bmod4$ one has
$\Pr(A_p\ {\rm odd})=2p/(p+1)^2$. At $p=3$ exactly one of the two
leg valuations is positive, and the parity expectation of their
sum is $-1/2$. Thus the second circle can give zero pair mean with
strictly positive triple mean. On the first circle both shifts
concentrate at a half turn, and the specified sign interval has
mean pair value close to $1-4b$, with equal values for either
leg. Its triple mean stays close to $1-2b$ and is strictly
positive at the selected root. All three pair means then vanish
for the independent product sign.

The ratios $r_p=1-4p/(p-1)^2$ are strictly increasing, permitting
the three required linearly independent tag vectors. Every
repeated selector site forces a repeated sign label and hence
zero finite sign product after integration. Conditional on
distinct sites, each specified ordered selection of three labels
has probability $9^{-3}$. Only one block with all three labels can
survive. The local coefficients from the sign flips give exactly
the displayed basis. The normalizations obey $\|Jf\|_\infty<8/3$
and $\|Kg\|_\infty<4/3$ under the stated unit bounds. Thus the
conditional sign means are legal simultaneously for every pair
on the same system. Dividing the triple sign moment by eight
and using the two common leading compressed limits gives
$\tau\kappa/(4\cdot9^3 M^2)>0$.

For exact independence at distinct times outside the conic,
write $\zeta=\exp(\pi i/4)$. The four labels use
$\zeta(aF_1+bF_2)+iabF_3$. Convexity at the four unit vertices
gives the common bound $2+\sqrt{10+2\sqrt{17}}$ on the sum of
moduli. Increasing the first bound by $0.001$ costs at most
$0.004$, so twice the resulting bound is below $\sqrt[3]{2000}$.
At a surviving frequency the three signed time squares add to
zero. The sum over $a,b$ kills repeated labels. With the third
input at time one the coefficient is $\zeta^2(-i)=1$, and
with another at time one it is purely imaginary, cancelling with
its conjugate. The triple sign moment is therefore $8/2000$
times the indicated sum of two coefficients before conversion
to indicators. This gives the interval scaling $1/1000$.

Pair and triple sign moments imply the stated independence by
expanding binary probabilities. Mixing of the added factors
follows from disjoint shift blocks and finite Fourier tests on
the compact group, since $d^2v=w$ has at most one solution for
nonzero vectors of frequencies. The almost sure subsequence for
the density statement can be taken on the one countable list
of products of at most three integer translates. The same
Følner sequence then computes all the required densities.


## Hypotenuse null space

I checked no-exact-factor.tex, Git blob
f54bb18d2a5a5e18a936524a61d7039bc4882779. The finite-dimensional
version of the prime tail estimate in note 182 has boundary
second-moment cost
$N^{-1}(\sum_{p\le N^{1/10}}p\|a_p\|)^2=O(N^{-3/5})$.
For the convolution operators the common no-shift event at one
prime has probability at least $1-4/(p+1)>1/2$. Every finite
head is invertible after restoring the deterministic translation.
Since all operators commute, the tail operator is the full
expectation times the inverse of that head. Thus strong
convergence of the tails to the identity proves dense range
of each full expectation and of its adjoint. No uniform inverse
bound is needed on the finite heads.

After factoring out the common centre, weak vanishing of the
translated third test suffices for scalar mean square by compact
exhaustion of the two fluctuations. For necessity, testing one
leg with the constant function gives all pairings with the
dense range. For a fixed leg instead, the difference of the two
leg times has a limiting operator with dense range and adjoint
range, so no nonzero leg test vanishes against all partners.

The path for a downward closed family $\mathcal F$ always has
a coordinate at least $j$ on any forbidden support at stage $j$.
Mixing gives vanishing of the corresponding elementary tensor
coefficients, and density suffices. Each allowed support is
contained in a maximal member which occurs periodically. The
corresponding vertices act identically there. Orthogonality of
the tensor summands prevents any cancellation between them.
The trivial or full families cause no exception. In the stated
two-coordinate case any sufficient factor must contain each
one-coordinate space, hence the whole product. Truncating and
subtracting conditional expectation gives dense bounded tests
in the orthogonal complement of any candidate factor. This
establishes the bounded-input assertion. The negative result
concerns exact vanishing by orthogonality alone and is compatible
with a sufficient factor followed by an operator test.

## Entropy and moving phases

The three simplification drafts checked are
squares-horizontal-entropy.tex (88d36514516cf4607434c32657f5d8c905f3410c),
squares-horizontal-dilation-entropy.tex
(54aeb75b64c0dbf0104ad34f3367a48e6412753f) and
squares-horizontal-entropy-return.tex
(01421b826f5208fe7d22ab81ead6a84885a3204f).

1. The conditional finite-set infimum follows from the entropy
   cover inequality with each site counted $|A|$ times. For
   conditioning on the revealed factor the conditional chain
   identity follows by approximating the entropy on one fixed
   finite set with a finite partition and using that translates
   centred outside the Følner set cost only a boundary error.
   Relative independence in the joining before the limit and
   upper semicontinuity of the entropy rate give addition of
   the two entropy rates on every finite rectangular test in
   the limit. Conditional copies of a binary event have additive
   entropy rates. Thresholding its conditional mean at continuity
   levels and predicting by empirical frequencies therefore gives
   zero entropy on the first coordinate. Since both copies
   agree on the Pinsker factor, the limiting joining is the
   relative independent one.
2. The derivative of the finite reveal entropy is the sum of
   negative conditional mutual informations with each site
   excluded in turn. Reinserting that site multiplies by $1-p$.
   Extra labelled sites cost at most $\epsilon^{-1}$ each by
   conditioning on all their prior selection statuses.
   The chain rule and bounded multiplicity therefore give
   $O_k(BH(W)/(L\epsilon^{k-1}))$. The moving polynomial phase
   estimate follows by differencing and grouping many close
   multiples of the leading coefficient near the same integer.
   Partial summation removes the small residual monomial.
   Iteration excludes any irrational limiting coefficient.
3. For $N^2$ rational pairs and two inputs, $\epsilon=1/N$
   suffices with partition entropy $o(N)$. Removing gcd above
   $B$ bounds multiplicity by $B$. Prime powers above
   $N/(\log N)^3$ dividing $m+n$ cost $o(1)$ by the prime
   reciprocal sum on that short top range and the squarefull
   tail. The logarithm of the indicated least common multiple
   is $o(N)$. A single quantized evaluation for each character
   provides all retained evaluations with uniform $o(1)$ error.
4. At fixed $s=m+n$, the geometric sum forces a bounded
   representative modulo $s$ on a positive proportion if the
   exponential mean stays away from zero. Passing to the limit
   of the finite coordinates forces a sparse exceptional set,
   proving uniform cancellation when the limiting character
   lies outside $E_1$. The conditional positive-mass classes can
   be enumerated via auxiliary random seeds fixed by Fubini.
   Truncation of their $E_1$ errors follows by the sparse
   tail and square-divisor estimates. These steps justify both
   the moving projection and removal of conditional diffuse
   classes.
5. In the countable-list case, truncate the surviving classes
   and use the additive pair estimate with the multiplicative
   line weights to remove cross terms. Each diagonal term is a
   squared norm by independence of $m,n$ on the grid. The mean
   of the constant-frequency term tends, within the approximation
   error, to the sum of squared $E_1$ projections of colour
   indicators, at least $1/k$. This gives the claimed $1/k^2$.

