# Fixing the parameters in the averaged structure theorem

[Frantzikinakis and Host, Theorem 2.1](https://arxiv.org/pdf/1403.0945#page=7) places the positive integers $Q,R$ before the length $N$. In their [proof, equation (8.19)](https://arxiv.org/pdf/1403.0945#page=53), the chosen index is written as a function of $N$ as well as the other data. The ordinary [energy increment](Pythagorean/FHIteration.lean) gives a common upper bound for $Q,R$ and selects them separately for each length. Here we prove the stronger order of quantifiers directly.

The argument below is independent of the higher-order inverse theorem except for the supply of smoothings at the desired order. The Lean input [AtOrder](Pythagorean/FHOrder.lean) is proved unconditionally for $U^2$, and for all fixed orders under the [additive inverse hypothesis](Pythagorean/HKInverse.lean). The [main guide](host-kra-route.md) explains that part of the argument.

* [Fixed plans](Pythagorean/FHFixed.lean) give a bound $B$ depending only on the order, the tolerance and the control function. Each probability law then admits a pair of Fejér plans, fixed before $N$ and $M$, for all primes $M\ge N\ge 2B$. On a given cycle the kernels work simultaneously for every such prefix and every individual function.
* [Maximal plans](Pythagorean/FHMaximal.lean) give an integrable upper bound on the error valid for every prefix of each sufficiently large prime cycle. The integral of the bound is at most the prescribed tolerance. The upper bound can depend on the individual function.

## The point of the extra argument

Write $u_{N,M}$ for $f$ on $[1,N]$ extended by zero on the rest of the cycle of size $M$, with $M$ representing zero. A plan specifies a period $Q$ and a positive multiple $W$ of $Q$ giving the Fejér bandwidth. Refinement means that the new period is divisible by the old one and the ratio $W/Q$ does not decrease. This orders the multipliers pointwise between zero and one.

Consider a long finite list of pairs $P_j\preccurlyeq P'_j$ of smoothing plans. The second has the precision prescribed by the first, as in the ordinary selection argument. The periods of each later pair are divisible by every earlier second period. Choose the first plan of the later pair to have a sufficiently small $U^2$ remainder for testing against all earlier periods. This order of choices is formalized in [the chain construction](Pythagorean/FHChain.lean). Write $e_j$ for the increment applied to $f$ on the $j$th prime cycle, with prefix length $N_j$ and ambient length $M_j$. Thus $e_j=(K'_j-K_j)*u_{N_j,M_j}$ and $N_j,M_j$ may vary independently across the list.

Parseval and the ordered multipliers give

$$
 \left(\mathbb E_{M_j}|e_j|\right)^2
 \le \mathbb E_{M_j}|e_j|^2
 \le \Re\frac1{M_j}\sum_{n\le N_j}f(n)\overline{e_j(n)} .
$$

The last inequality follows because a multiplier difference $t$ lies in $[0,1]$, so $t^2\le t$. See [the gain estimates](Pythagorean/FHGain.lean). We will control the sum of these correlations for **the same function** $f$ at the different lengths. Integration over $f$ then rules out choosing a separate bad length for every pair.

## Sampling the small-prime part

Write $d_K(n)=\prod_{p\le K}p^{v_p(n)}$, let $S_K=\{n:d_K(n)\le K\}$ and put $\rho_K=\varphi(K!)/K!$. An integer belongs to $S_K$ precisely when it has a representation $n=dr$ with $d\le K$ and $(r,K!)=1$. The representation is unique. Its natural density is $a_K=\rho_K H_K$, with $H_K=\sum_{d\le K}1/d$.

The [uniform lower bound](Pythagorean/FHRates.lean) is elementary. For $p\le K$ prime, use $v_p(N!)\le N/(p-1)$ and $v_p(K!)\ge\lfloor K/p\rfloor\ge K/(2p)$. This gives $K v_p(N!)\le4N v_p(K!)$. Thus

$$
 \left(\prod_{n\le N}d_K(n)\right)^K \mid (K!)^{4N}.
$$

For $K>1$ the [product bound](Pythagorean/FHSmallMass.lean) implies that at least half the integers up to $N$ have $d_K(n)\le K^8$. Counting the possible representations with $d\le K^8$ and letting $N$ grow gives $1/2\le\rho_K H_{K^8}$. The harmonic sum is at most $9H_K$, so $1/18\le a_K\le1$. In particular $\rho_K\le 1/H_K\to0$.

For fixed $K$ and $L\ge K$, the density of $S_K\cap S_L$ is

$$
 \rho_L\sum_{d\le L}\frac{1_{S_K}(d)}d .
$$

This is because $d_K(dr)=d_K(d)$ for $(r,L!)=1$. Dividing the sum by $H_L$ gives a logarithmic average tending to $a_K$ by [partial summation](Pythagorean/FHMix.lean). The covariance is therefore small for sufficiently separated cutoffs. Choose $m$ such cutoffs, all above any prescribed lower bound, with total off-diagonal covariance small enough that

$$
 \mathbb E_{n\le N}\left|\sum_K(1_{S_K}(n)-a_K)\right|^2 \le 2m
$$

for all sufficiently large $N$. Consequently [Cauchy–Schwarz](Pythagorean/FHSampleVariance.lean) gives, for every test $u$ bounded by two,

$$
 \frac m{18}\left|\mathbb E_{n\le N} u(n)\right|
 \le \sqrt{8m}+\sum_K\left|\mathbb E_{n\le N}1_{S_K}(n)u(n)\right|.
$$

This step is needed because the correlation could otherwise be carried by the complement of a particular $S_K$.

## Bringing different lengths onto one interval

For a selected $K$, the contribution from $S_K$ to a test against $e_j$ can be written as

$$
 \frac1{N_j}\sum_{\substack{r\le N_j\\(r,K!)=1}}
 f(r) \sum_{d\le \min(K,\lfloor N_j/r\rfloor)}
 f(d)\overline{e_j(rd)} .
$$

Only coprime multiplicativity has been used. Group $r$ by $D=\lfloor N_j/r\rfloor$. For $D<K$ the asymptotic coefficient of a normalized inner average is $\rho_K/(D+1)$. For $D\ge K$ together it is $\rho_K$. These weights sum to $a_K\le1$, and the total weight on bounded $D$ tends to zero. For fixed $K$ there are finitely many counts, so estimates with arbitrarily small additive slack hold uniformly above a length threshold.

At each large $D<K$, choose a maximizing $r_j$ separately for each test. The resulting functions $d\mapsto e_j(r_jd)$ are almost orthogonal on the **same** interval $[1,D]$. Indeed, the earlier test changes slowly along its period on this interval because $r_j D\le N_j$. The later test still has small sums on progressions of this period. To transfer small sums, divide the $d$ interval into blocks of the later period. Coprimality permutes the residues in every block. Values on a residue class can be compared with the corresponding values on the full block of length $r_j$ times the later period, with an error tending to zero as $D$ grows. The finite Gram bound now applies to the single vector $(f(d))_{d\le D}$. The [cofactor identity](Pythagorean/FHRows.lean), [distribution of lengths](Pythagorean/FHBuckets.lean) and [maximization](Pythagorean/FHEnvelope.lean) implement this reduction.

The order of choices matters. First choose the number of tests, then their periods and widths, then a lower cutoff for $D$, then the finite collection of sampling cutoffs, and finally the minimum length. All these choices must precede the law. The pair chosen from the finite list may depend on the law.

## Why the sampled tests are nearly orthogonal

For each increment take the test

$$
 v_j(n) = (N_j/M_j)\,\overline{e_j(n)}.
$$

With this convention the correlation uses $1/N_j$ and the normalized test has magnitude at most two. If $p_j$ is the second period in the pair, divisibility of the first period into $p_j$ gives $|v_j(n+p_j)-v_j(n)|\le A_j/N_j$ for a constant $A_j$ determined by the two plans. See [the normalization](Pythagorean/FHNormalize.lean) and [the bounds for an increment](Pythagorean/FHStage.lean).

Choose a later pair so that $p_j$ divides its second period $p$. Make the $U^2$ norm of the first remainder small. By [ordered multipliers](Pythagorean/FHGain.lean) the later increment has at most that $U^2$ norm. Expanding a $p_j$-periodic weight in ordinary characters, the [moving Fourier estimate](Pythagorean/FHPeriodicTest.lean) gives the following for the later normalized test $v$, with its own prefix length $N$ and any $p_j$-periodic weight $w$ bounded by one.

$$
 \sup_{X\le N}\left|\sum_{n=1}^{X}v(n)w(n)\right|\le \eta N.
$$

Here $\eta$ can be prescribed using just the earlier pairs. This argument uses the common $U^2$ structure estimate. The higher-order assumption enters the choice of the second kernel, which enforces the target uniformity for the noise.

Take $r$ coprime to $p$ with $rD\le N<r(D+1)$. To compare the dilated and original sums, write each $n\le rX$ as $r(d-1)+t$ with $1\le t\le r$. For this $t$ choose $0\le b<2p$ so that $r(b+1)\equiv t\pmod p$. Replace $v(r(d-1)+t)$ by $v(r(d+b))$. The arguments differ by at most $2r$ steps of size $p$. The corresponding weight on the original interval is $w(r^{-1}n)$, with the inverse taken modulo $p_j$. The total error for this $t$ is at most $2A+8p$ from the steps and the two boundary intervals. Summing over $t$ gives, for $X\le D$,

$$
 r\left|\sum_{d=1}^{X} v(rd) w(d)\right|
 \le \eta N+r(2A+8p) \le 3\eta rD
$$

as soon as $2A+8p\le\eta D$. This is the [residue shift](Pythagorean/FHResidueShift.lean) and [dilation estimate](Pythagorean/FHDilation.lean). The earlier sampled test changes by at most $A_j/D$ along its period. [Summation by parts](Pythagorean/FHSummation.lean) on each residue class now bounds the normalized cross-correlation by $6\eta(2p_j+A_j)$. This calculation works with different cofactors for the two tests.

## Selection and the stronger error estimate

Choose $J$ so that $8\le J\delta^2$ and make the last bound at most $\delta^2/2$ for every pair. The [Gram estimate](Pythagorean/FHRowGram.lean) bounds the sum of absolute correlations with $f(d)$ by $J\delta$ on each sufficiently long common interval. The [short interval argument](Pythagorean/FHShortRows.lean) bounds the contribution of a given $K$ by $5J\delta$. The weights $2\rho_K/D$ for $D<K$ and $2\rho_K$ at $D=K$ sum to at most four. The remaining $J\delta$ covers the small lengths and the terminal group by $\rho_K\to0$. Taking $8\le m\delta^2$ makes the square-root error above at most $m\delta$ per test. The [comparison theorem](Pythagorean/FHCommonRows.lean) then bounds the sum of the original correlations by $18(1+5)J\delta=108J\delta$. Taking $\delta=\varepsilon^2/108$ gives

$$
 \sum_{j=1}^J \mathbb E_{M_j}|e_j| \le J\varepsilon
$$

by Cauchy–Schwarz and the initial energy inequality. The [list bound](Pythagorean/FHListBound.lean) holds for every choice of the length attached to each term.

For a fixed law on the functions, if each pair had a bad length, choose one such length for each and integrate this last inequality to get a contradiction. This gives [a fixed pair](Pythagorean/FHJointChoice.lean). One can also take the supremum for each term separately before integrating, since the bound holds for every list of lengths. These are countable suprema of measurable functions bounded by two. [Taking suprema](Pythagorean/FHSupremum.lean) therefore gives one pair for which

$$
 \int \sup_{\substack{M\ge N\ge 2B\\ M\ \mathrm{prime}}}
 \mathbb E_{x\in\mathbb Z/M\mathbb Z} |e_{N,M}(f,x)|\,d\nu(f)\le\varepsilon.
$$

The supremum is over the two lengths. The error is still averaged over the functions, as required in Theorem 2.1.

To include even the shortest prefixes, use $\varepsilon/2$ for the preceding construction and note that the initial energy inequality and $|e|\le2$ imply

$$
 \left(\mathbb E_M |e_{N,M}(f,\cdot)|\right)^2\le 2N/M .
$$

The [short-prefix estimate](Pythagorean/FHShortPrefix.lean) thus controls $N<2B$ by $\varepsilon/2$ as soon as $M$ is sufficiently large in terms of $B,\varepsilon$. Adding $\varepsilon/2$ to the preceding majorant now covers every prefix. This yields the final [maximal theorem](Pythagorean/FHMaximal.lean) with a possibly larger threshold $2C$ and the bound

$$
 \int \sup_{\substack{M\ \mathrm{prime},\ M\ge 2C\\ 0\le N\le M}}
 \mathbb E_{x\in\mathbb Z/M\mathbb Z} |e_{N,M}(f,x)|\,d\nu(f)\le\varepsilon.
$$
