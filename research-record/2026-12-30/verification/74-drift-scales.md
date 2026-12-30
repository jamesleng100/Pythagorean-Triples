# Scale inequality for the real displacement

Verification worker, 2026-12-30 06:25 UTC. I checked squares-drift-scales.tex against the estimates in squares-log-drift.tex, reviewed in note 70. The assertions pass my checks with the stated fixed $\delta$.

## Uniform estimate

For a chosen generator of prime norm $q$ in the range $R^2/2<q\le R^2$ and any allowed test prime $p$, the class of the generator modulo $p$ is a unit. Thus setting a local test term to zero on nonunits does not affect the target. The product of the even sieve truncations is nonnegative. In the independent model, after conditioning on the sieve marks and the unit statuses of the tests, the unit residues remain independent and uniform on their respective groups. This holds even for primes common to the two lists since the split norm divisibility mark only records nonunit status. With the inactive test coefficients set to zero, the rotating-line bound of note 70 applies with the same constant. Integrating over the fixed archimedean compact set and using the $O(1/\log R)$ upper sieve bound pays for the logarithmic weight.

For the lattice comparison expand the square as well as the sieve. The joint modulus divides $dpp'$ even in the overlapping cases. At a fixed residue and after division by $K$, each smooth factor has uniformly bounded $C^1$ norm since its $O(K)$ terms have $|w|/\sqrt K=O(1)$. The normalized total grid error over one modulus is therefore $O(dpp'/R)$. Cauchy–Schwarz gives $\sum p|h_p|\ll e^{2\delta T}\|h\|_*$, and $\sum_{d\le R^{1/4}}d\ll R^{1/2}$. Thus the comparison cost is $O((\log R)R^{-1/2}e^{4\delta T}\|h\|_*^2)$, absorbed since $R\ge e^{T/5}$ and $K^{-1/2}\ge e^{-3\delta T}$.

## Local coefficients and the weighted estimate

For the split test form the local mean valuation is $2/(p-1)$ and the self-covariance is $(1-\omega_p)2/(p-1)=2(p-1)/p^2$. For another form with mean valuation $m$ the joint first moment with the test is $(2+m)/p^2$, by the disjoint projective roots. Subtracting $\omega_p m$ gives $-2/p^2$ at split primes and $2(p-1)/(p^2(p+1))$ at inert primes. With $\sum I_i=0$ and $I_3=-2$, the three stated values of $\kappa_{j,p}$ follow. At the smallest possible $7\bmod8$ prime they are still above $1/2$ since $I_1>1$.

The minimizing coefficient is bounded by $O_g(1+V)$ using the fixed prime 7. The contribution from subtracting this logarithmic term has the extra smooth-grid factor $N^{-1}$ since each local test is centred. At $q\le e^{3\delta T}$ the retained prime powers up to $e^{6\delta T}$ and the test modulus fit inside the grid comparison. The tail beyond this power cutoff costs $O(Te^{-6\delta T})$ per $q$ for both lattice and model, and the sum over $q$ costs at most $e^{3\delta T}V$ before the additional test bound $e^{\delta T}\|h\|_*$. These errors are exponentially small times $1+V$. The large-prime powers, inert contributions and intersections cost at most $O(e^{-2\delta T}V\|h\|_*)$ by Cauchy–Schwarz with $\sum_{q>e^{3\delta T}}q^{-3}$. For $K>e^{6\delta T}$ the periodic estimate contributes a factor at most $e^{-\delta T}\|h\|_*$ after summing the test moduli, so these terms are negligible too.

In the remaining blocks the integral of $B_K(t)^2\,dt/T$ is $O(V^2/T^2)$ since each prime occurs for length at most $\log 2$ and has $\log q\ge T/3$. Thus the rotating-line estimates sum to $O_\psi(V\|h\|_*/T)$ and the same-form discrepancies cost $O_\psi(V/(pT))$ per test prime, including the bounded change in dyadic blocks at the cutoff. Summing the latter with $|h_p|$ costs $O_\psi(V\sqrt{\log T}\|h\|_*/T)$. The condition $X/p<q\le X$ integrates exactly to the signed weight on $[\log q,\log q+\log p]$ supported in the scale range. This proves the dual estimate.

## Derivative and iteration

The identity $F_{\psi'}(x)=T(F_\psi'(x)-F_\psi'(0))$ follows by integration. Since $\int\psi'=0$, the dual estimate with this test controls the weighted square sum of derivative differences at the test primes. On each full logarithmic unit interval at sufficiently large $k$, the reciprocal mass of these primes is $\gg1/k$. Selecting one point there below the weighted root mean square and using $F_\psi''=O(V/T^2)$ gives the claimed pointwise bound on that interval and the possible final incomplete interval. The first bounded intervals are handled directly by the second derivative estimate. Cauchy–Schwarz gives $\sum_{k\le x}\sqrt{k b_k}\ll(1+x)D_T/T$, proving the stated linearization uniformly.

For the original test, the $O(1/p)$ ratio error multiplying $F_\psi(\log p)$ costs $O(V/T)$ in the weighted norm since $\sum(\log p)^2/p^3<\infty$. The linearization error costs $O(D_T)$ by the sum of squared logarithms with weight $1/p$. The same sum on common primes $1\bmod8$ has lower bound $\gg T^2$ at the fixed cutoff $e^{\delta T}$, so the two candidate slopes differ by $O(D_T/T)$, as required.

Finally $V$ is nondecreasing. If bounded, the minimizing coefficients have a convergent subsequence and the residual has finite weighted square sum by passage on each finite prime list. The dyadic hypothesis of the earlier logarithm theorem follows. Otherwise, iterating the displayed scale inequality above a fixed large threshold gives the arithmetic sum of $\log T-j\log(1/\delta)$ over $(\log T)/\log(1/\delta)+O(1)$ steps and a loss $O((\log T)\log\log T)$. This yields the claimed growth alternative and scalar recurrence consequence. Arbitrarily fast growth outside the stated sequence condition remains untreated by this argument.

## Source digests

    22ae5a0894009f36bd3ed23b0a707b3bd9c19d920a323dbf799a50b40a138a95  exploration/simplification-dec30/squares-drift-scales.tex
    2d92eafd87b0450beb799aeebe9ac0f88aca41d63074abd7077666ac6fb507b0  exploration/simplification-dec30/squares-log-drift.tex
