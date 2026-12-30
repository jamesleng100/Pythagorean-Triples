# Thin logarithmic coefficient sets

Verification worker, 30 December 2026, 09:12 UTC.

I checked the profile tolerance extensions and the thin-set proofs in the simplification drafts. Notes 117 and 123 concern the earlier prime comparison and cofactor estimates. The averaged version with $2d+d'<1$ is the most direct. I found no failure in that version. Here is my check.

## Scale and widths

The large-prime lemma permits restricting the conditioning prime of the Gaussian norm to $1\bmod 8$. Its original harmonic mass is halved asymptotically. The mixed second moment estimate still bounds the sum over this subset by Cauchy--Schwarz, and restricting the upper sieve costs only the fixed normalization ratio. With the resulting smaller positive constants the same mean gain over one half gives a positive portion of the three-large-prime event. On the latter each largest prime exceeds $Y^\delta$, so all are controlled at the top shells when $T/2\le\log Y\le T$ and $2^{-j_0}<\delta/2$.

The independent cofactor comparison uses three local factors rather than four. The third splitting set now comes from the Gaussian norm. The exponent of the sieve product is three by the reciprocal prime sums of the three splitting sets. Every index outside the fixed modulus is assigned to just one of the pairwise coprime cofactors on primitive inputs, and the product is at most $Y^{1-\delta}$. Thus the original lattice error estimate works with $6\sigma<\delta/2$. Summing the leading weights with the original exponential correction gives the same square-root majorant. Fixed common divisors can be removed and restored by the original packing argument.

The dyadic bin count for the widths is simultaneous for finitely many homomorphisms. A violating maximum on a top shell must occur among the first $L+j_0+10$ visits to its bin, and each visit can be such a maximum for at most $j_0+1$ indices $n$. The bound on the diameter controls the total number of bins through $n\le N$. Taking $K$ sufficiently large in $Z=KL$ leaves a positive fraction of indices good, and a diagonal exhaustion of the lower cutoff makes the earlier shells tend to infinity. Their retained harmonic mass stays bounded below for all sufficiently small fixed $\eta$.

## Small widths and the smaller primes

When $R_*\le2^{MZ}$ the number of slope choices is bounded at fixed $L$. At fixed other variables the first cofactor must have $h(d_1)-c_1\log d_1$ in a bounded interval. A fixed-width majorant and the cutoff Gram estimate imply a bounded clipped square sum on $S$ through $X^\theta$ if the cofactor mass does not vanish. The Gram estimate is uniform in the real frequency, even when $c_1$ is larger than any fixed power of $X$. The later frequency restriction from the four-slot argument is not used here. Comparison on a fixed prime set of large harmonic mass bounds any offending sequence of coefficients, so subsequence convergence yields the prohibited square condition.

In the large width case the separated pair of sets of smaller primes in each selected earlier shell follows from minimality of the quantile interval. If the two quantiles of tail mass $\eta/4$ were closer than the claimed gap, their closed intervening interval would already contain all but $\eta/2$ of the coefficients. The marked divisibility count has mean $\gg\eta^2 L$ and variance $O(L)$ by disjointness of the shells and independence in the residue model. Its first two moments involve products of at most four primes through $X^{2^{-10}}$, and the total grid error tends to zero uniformly for $Y\ge X^{1/2}$ since $8\cdot 2^{-10}<1/4$. These estimates need only apply before primitive restriction, giving the required upper bound on failures also on the smaller event.

On a selected separated set, the normalized variable $x=(h(p)-c_1\log p)/R$ stays a fixed distance from zero in the range where small intervals are used. The uniform additive error is harmless since $rR\ge H\ge1$. For sufficiently small $r$ a nonempty test $|x-u|\le r$ therefore requires $|u|\gg1$. The covering hypothesis gives $O(r^{-d})$ intervals for the possible coefficients, and within each the prime logarithm lies in an interval of length $O(r2^k)$. The harmonic prime mass is $O(r)+o(1)$ uniformly as $k\to\infty$ at fixed $L$. This yields exponent $1-d$ as stated.

## Scale average

For each fixed top coefficient triple and one marked endpoint prime, the split weight comparison $\nu_1(pv)\le2\nu_1(v)/p$ permits dropping the cutoff on $pv$. The remaining inequality has the form
\[
       |aRx+F+\lambda D(a)|\le C_1H
\]
with $F$ independent of $x,\lambda$. Put $u=T|D(a)|/R_*$ and $\epsilon=H/R_*$. The allowed scale fraction is $O(\epsilon/(\epsilon+u))$, and the possible marked primes have $x$ in an interval of length $O(2^Z(\epsilon+u))$, bounded below at the tested resolution by $H/R$. Combining the two estimates gives $O(\epsilon\,2^{(1-d)Z}(\epsilon+u)^{-d})+o(1)$. If the length exceeds one, the trivial bounded-mass estimate implies the same bound.

The angular variable $a=1+\sin(4\arg y)$ has bounded density in the stated sector. A normalized nonzero affine function on $[0,2]$ with maximum endpoint modulus one has uniformly integrable negative $d$-th power for $d<1$, by separating the cases of derivative below $1/4$ and derivative at least $1/4$. Applying this with the dyadic spread $r$ of the coefficients gives the factor $r^{-d}$. At fixed third coefficient, each endpoint has only $O((r/\epsilon)^d)$ choices on this spread range by local covering and separation. Summing $r^d$ is bounded for positive $d$, which may be assumed by a small increase. The third coefficient contributes $O(\epsilon^{-d'})$. The total cost is bounded by
\[
        O\big(L\,2^{(1-d)Z}\epsilon^{1-2d-d'}\big)+o(1),
\]
vanishing in the stated order of limits. The averaged comparison uses Cauchy--Schwarz only after this union of profile choices, so the leading constant need not grow with their number.

## Earlier variants and tolerances

The previous fixed-scale proof with $d<1/3$ has the same local comparison. Its dyadic Fourier estimate for the first two coefficients costs $O(J^{2d-1})$ in squared norm after the $(t,\theta)$ change of variables. The third costs $O(J\min(1,(b_0J)^{d-1}))$, including the unused case since then $b_0\le2\epsilon$. The square-root product sums to $O(b_0^{-d})$ by $3d<1$. This cancels the third list-size correction. That proof establishes a pointwise analogue of the earlier logarithmic discard display at $Y=X$, which suffices for its formulation. The earlier four-endpoint variant with $d<1/4$ pairs the two disjoint endpoint pairs instead and sums $J^{2d-1}$ before the four list factors.

In the growing-error variant, dividing by $L_X$ preserves all fixed-prime bounds. The truncated square condition through $X^\theta$ directly contradicts the assumed diverging infimum, since the omitted terminal harmonic sum is bounded. For the rapid-growth variant the largest prime has strictly larger logarithm by a positive multiple of $T$ unless two top logarithms are exceptionally close. In the separated case the exponential in the growth assumption dominates the $O(T)$ prime terms even with arbitrary signs. The close-pair event forces two cofactor logarithms within $\epsilon T+O(1)$ and costs $O(\epsilon+1/T)$ in the comparison model by partial summation.


## Sources at 09:12 UTC

```text
4433fd3e446881303dd1c4c68689c4a3eaf8ac5848e94d7bd62d0f62d29d1a54  exploration/simplification-dec30/squares-profile-tolerances.tex
59e048aad378a0b8bde6b1806e1a6a2153d15e2dbc3d461e92be5cee90e3f9ef  exploration/simplification-dec30/squares-real-vector-thin.tex
e4cece882711c47a3ef10e5ec4175318b6d1a9baa77fddc25e217f4f32f6d151  exploration/simplification-dec30/squares-real-vector-thin-three.tex
e82bdb72e18275872118f90c3502300412eb6ddf6a4adcddbc5f200c0f976be5  exploration/simplification-dec30/squares-real-vector-thin-average.tex
```
