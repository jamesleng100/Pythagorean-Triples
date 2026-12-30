# Conditional overlaps

Verification worker, 30 December 2026, 11:44 UTC. Reviewed the draft with Git blob ecbe27d0da6a85460997f5a8df63bf7f15e1f99c. The stationary support statement in Proposition 2.1 appears sound under the displayed assumptions. The following details address the uniformity issues.

## The two limits

The change of point in Theorem 1.1 is exact. With $y=(1-u)(x-1)$ in affine point notation, the four normalized terms are $y,ry,y+h,r(y+h)$ where $h=2(1-u)$. The finite approximation of the two conditional products requires fixed bounded tests on the extension and coefficient functions on the base which may move with $r$. The latter pass through conditional expectation. Thus an absolute relative mixing error on the fixed tests is sufficient.

The relative independent square over the pretentious part of the base is diagonally invariant under $T_{2a}$ by the sample change of point $v\mapsto T_{4a/(m+n)}v$. Translation errors are measured on fixed functions. At a fixed weight $W$ they can be estimated with $\|W\|_\infty$, since this limit precedes refinement. In constructing $W$, use the convention that the refinement by the translated partitions tests agreement after applying each required translation. Equivalently choose a symmetric Følner set. Under the limiting square law the conditional marginals of the truncated diagonal kernel are bounded by one. The same remains true after averaging the translated kernels.

Stone-space limits can include all clopen algebra indicators on the extension and their conditional expectations on the base. To build closed countable algebras take countably many rounds of adjoining rational level sets, translates and the required conditional expectations. The marginal formulas tested on this determining family yield the actual conditional probabilities. Bounded approximations in $L^1$ also test terms such as $\int |H(x)-H(x')|\,d\gamma$, by bounded simple functions on each input. These arguments use domination by $\|W\|_\infty$ at the first passage and domination by one along the second.


## Probability of agreement

Write $h_\alpha$ for a nonnegative summand function in the weight, $V'$ for the fixed domain of good approximations and $I$ for a sampling grid. Put

$$
 p_{v,\alpha}(d)=|I|^{-1}h_\alpha(S_d v)\mathbf 1_{V'}(S_dv),\qquad
 Z_{v,\alpha}=\sum_{d\in I}p_{v,\alpha}(d).
$$

With both endpoints restricted the unnormalized measure on $(v,\alpha)$ is $c_\alpha Z_{v,\alpha}^2\,d\beta(v)$. Every conditional order-two marginal of three fresh independent integers with distribution $p/Z$ gives exactly the original restricted weighted law. In particular the two comparisons with the reference $d_0$ cost at most twice the pair error in that law. Dividing by a possibly small $Z$ pointwise is unnecessary. The finite conditional partition can be fixed after $v,d_0$ and still has a common cardinality $C$ independent of the weights. Thus deleting the bad approximation pairs costs $o(1)$ at fixed weight, while the agreement probability is at least the restricted mass divided by $C$. The second limit of the restricted mass is $\beta(V')$, giving the desired strict positive lower bound. The support conclusion for the countable family of rationally scaled tests uses only a countable union of conditional null sets.

A small detail in the last sentence of Section 3 is worth specifying. If finite-prefix one-scale covering numbers at $\epsilon=1/(8k^2)$ stay bounded, then a greedy packing gives a $2\epsilon$-net for the full list on that fibre. The support property yields distances less than $1/(4k^2)$ on that net with positive conditional probability. The full-list distances are then less than or equal to $3/(4k^2)$, which still gives a strictly positive overlap of at least $1/(4k)$. This avoids a compactness assumption on the centres of successive finite-prefix nets.


## A version of the abstract obstruction with the correct one-index laws

The obstruction in Section 5 can use genuine projections $g_\pm$ of a single colouring even while preserving the entire one-index marginal of the sampled conditional couplings.

Let the base consist of independent uniform $U_j$ on $[0,1]$, $j\in\mathbb Z$, and the additional fibre of independent fair signs $Y_{q,j}$ for $q\in\mathbb Q$, $j\in\mathbb Z$. Use the random multiplicative characters $\chi_u$ of Section 4. With $v=v_2(d)$, take

$$
 (T_aU)_j=U_j,\quad (S_dU)_j=U_{j+v},\quad
 (T_aY)_{q,j}=Y_{q+a,j},\quad
 (S_dY)_{q,j}=\chi_{U_{j+v}}(d)Y_{q/d,j+v}.
$$

The affine identities and measure preservation follow directly. Relative additive mixing holds by disjoint finite supports after translation. The relative dilation factor at zero is precisely the base joined with $Y_{0,j}$ for all $j$. Inclusion follows from the kernels $Y_{0,j}Y'_{0,j}$, since the two multipliers cancel and the translated kernel depends only on the valuation. For the reverse inclusion expand the relative square in signs. Any monomial involving a nonzero $q$ in either copy has disjoint frequency supports as $d$ varies, in the sense that its finite set of nonzero rational positions is carried to a distinct set by each positive dilation. The translated monomials are orthogonal under the conditional product law, even with base-dependent coefficients, so the average over the near-one ratios tends to zero in norm. This excludes all such terms from the pretentious spectrum.

Take the four-colouring $F=(Y_{-1,0},Y_{1,0})$. Then $g_+$ is uniform on the two colours with first bit $Y_{0,0}$, while $g_-$ is uniform on those with second bit $Y_{0,0}$. Fix a single rational index $a$. On the sampled grids the base points coincide for all sufficiently large $j$ since $m,n$ are odd. On each layer $i$ the relative sign of the zero-coordinate outputs is $\chi_{U_i}(m/n)$, independent of $a$. These flips converge jointly to independent fair signs independent of the base by the squarefree-part estimate of Section 4. At nonzero fixed rational coordinates the initial indices $q/m+aD$ and $q'/n+aD$ can agree only on a fixed ratio of $m,n$, an event of limiting probability zero. Thus in the conditional coupling law, all nonzero-position signs of the two copies are independent in the limit. These conclusions describe the full one-index law by finite-coordinate tests.

Retain the base and the independent coupling on nonzero-position signs, but replace the joint law of the flips across $a$ by the opposite-child system of Section 5. Every one-index law is unchanged. The new process is stationary with the same fixed conditional marginals and the same one-index support property. At distance $l$ one of the respective comparisons is zero because the flip in layer $-v_2(l)$ changes between $a$ and $a+l$. This contradicts no genuine recurrence statement. Here it is specifically the relation between different indices which is lost when passing to the abstract process.

