# From a fixed-prime test to cyclic structure

[The reduction through Cube.Structure](Pythagorean/CyclicOnly.lean) requires a kernel with a common change of variables and a uniform remainder estimate. This note describes how to supply it. For what has been checked see the [work log](work-log.md).

**Paused.** The [drafts](drafts/) are excluded from the verified library. The external dependency was inventoried only. The [checked conditional proof](host-kra-route.md) uses a rank-one additive inverse hypothesis and does not need this external library.

## External result to connect

The target source is [AffineElliott.FH.finite](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineElliott/FixedPrimeInverse.lean), part of the formalization of [Brice Pouly's paper](https://doi.org/10.5281/zenodo.25210647). Its proof uses [Vojdanovski's formalization](https://github.com/Vlado-V/ordinary-chowla) and the [OpenAI progressions library](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions) via their port in that project. Use the two modules FixedPrimeInverse and [CyclicCut](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineElliott/CyclicCut.lean). The upper bound in the latter compares the cyclic and interval norms if twice the length is strictly smaller than the ambient modulus.

Take the progression of primes to be all primes by setting the modulus to one and the lower cutoff to zero. The required identity at $p$ tests $f(pn)=w_p f(n)$ for $p\nmid n$. Contrapositively, for a fixed order and accuracy the interval norm is small if every residue sum on every subinterval is small up to the bounded modulus provided by the theorem. To obtain [Shift.Test](drafts/Pythagorean/ShiftTest.lean) split $[1,N]$ into three consecutive blocks of almost equal size. Apply the upper bound to each translated block and the cyclic triangle inequality. A common larger integer can absorb the change from the block length to $N$ in the quietness threshold.

## Producing a remainder with the exact prime tests

Write $Q$ for the bound provided by the test and $A=Q!$. Extend the completely multiplicative phase $\chi$ by zero at zero. Subtractions of naturals truncate. Choose a random positive integer $V$ of finite support such that averaging a disk-valued function at $aV$ instead of $V$ changes the mean by at most $\eta$ for every $1\le a\le A$. For example multiply independent geometric powers of these finitely many bases. Shifting one exponent by one loses only the endpoints.

Let $u,v$ be independent and uniform on $\{0,\ldots,L-1\}$, independent of $V$. Put $b=AV(u+v)$, with $L$ a small fixed multiple of $N$ rounded down. Compare

$$s(n)=\mathbb E\chi(n-b),\qquad
s_*(n)=\mathbb E\chi(n-\gcd(n,A)b).$$

Their pointwise distance is at most $\eta$. For $p\le Q$ prime and $p\nmid n$ one has $\gcd(pn,A)=p\gcd(n,A)$, hence $s_*(pn)=\chi(p)s_*(n)$. Thus $(\chi-s_*)/2$ satisfies the fixed-prime identities exactly. Every $q\le Q$ divides every possible $b$, so each residue sum of $\chi-s$ is bounded by twice the largest shift using cancellation at the two ends. These observations give the required small interval sums for the repaired remainder.

## Returning to the original cycle

Use the law of $b\bmod M$, multiplied by $M$, as the kernel. It works for every $\chi$. For fixed $V$ its largest weight is at most $M/L$. Translation by $AV$ changes it by at most $2M/L^2$, by shifting $u$ by one before averaging in $v$. A common multiple of all possible $AV$ works for the kernel mixture. Since $M\le BN$, the required constants are independent of $M,N$.

Compare the cyclic convolution with the zero extension of $s$. Only the ends of the interval contribute, within the largest possible shift of each end, including any wrap around the cycle. The $L^1$ distance between the actual remainder and twice the padded repaired remainder can therefore be made arbitrarily small. The Gowers moment is Lipschitz for that distance on uniformly bounded functions, by induction on the moment index. Choose the tolerance for the fixed-prime test first, then $\eta$, then the support of $V$, and finally the small ratio $L/N$.

## Build boundary

The fixed-prime source is pinned to Lean and Mathlib 4.37.0. The first complete conditional reduction uses 4.33.0. A result checked in just one of these environments cannot be silently inserted in the other. Before a combined check, inspect the transitive import closure and the runner resources. Limit concurrency and build only the dependencies of the two specified modules. The other results and entry points of AffineElliott are unnecessary here.
