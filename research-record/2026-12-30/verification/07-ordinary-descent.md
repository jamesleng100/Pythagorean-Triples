# Conditional inverse statements on the original space

Review on 2026-12-30 from 02:30 UTC, covering §§47–48 and §59. The manuscript is a proposed proof. This report checks these deductions on the hypotheses of the preceding joining and sating arguments. It does not assert independent validation of every input to the full manuscript.

| Source | SHA-256 at review |
| --- | --- |
| `sections/descent.tex` | `24230c949ff123303ebd5e75e348cf2078ec69e23cc91cbf144b5d25e805992c` |
| `sections/actual.tex` | `7f62444f4ec264cac560e978788044b6f56c70d24061957ecc35f173db994c2f` |
| `sections/four.tex` | `099fa42c19c45fa23cc629e71088092ff34a23e35af5117dbe4f786cb4d9d9af` |

## Scope

Write $D=\mathbb Q_{>0}^{\times}$ and $P=(2mn,m^2-n^2,m^2+n^2)$ on the ordinary triangle $1\le n<m\le N$. The original probability extension $X\to B$ must satisfy $M(X\mid B)$ in the manuscript, including the two-independent-ratios condition. The factor $B$ need not be trivial. No ergodicity is used. The exact-line construction on the sated extension $Y\to U$ is an input. All the sigma fields in this review are understood up to completion.

### Marks and conditional errors

For a countable dense family of bounded triples choose a subsequence attaining each upper limit and use the pointwise complex sign of the error on $B$. The resulting marks must be recorded as coordinates of the **initial** state for testing the limiting parameter. The shift list includes all $s\in D$ and all specified maps down to $B$. They are observable in the base array and hence in its enlargement $\mathcal Q$. In a construction with two replicas or several slots the list must include all their projections. Arbitrary bounded marks at the starting base are absorbed by the absolute conditional moment estimates. They need no separate independence in the limit. A mark that is an arbitrary function of the whole starting extension would require a different argument.

At a single translated state the laws on the earlier spaces stay fixed. Projection of the enlarged base at inverse limits still preserves $\operatorname{Law}(x\mid U)=\mu_b$ by convergence of conditional expectations. These observations allow the countable marked tests in the original sating argument. Replacing one input at a time incurs at most twice its $L^1$ error for the conditional correlation minus the product of means. The right hand side of the bound changes by at most the $L^2$ error. This deals with the countable choice of tests.

## Two replicas over the original point

Use $Z=Y\times_X Y$ and the enlarged parameter $V=C(Z\mid U_1\vee U_2)$. Conditional on $b$, the two $u$ coordinates are independent since the law of either given $x$ depends only on $b$. Each row has marginal $\eta_{u_a}$ given $V$ by preservation. At a fixed outer parameter, condition also on the entire second row. For any separated two columns their joint law is the product of their own column laws conditioned on their respective second coordinates. One way to check this is to use the sated field $\mathcal Q\vee\mathcal O_J$ with $J$ those two columns. The conditional density identity for testing the second row then uses only its entries in $J$. Reverse the order of conditioning and use independence of these columns given the parameter. This gives exactly the required two column kernels.

For a matched relation $\chi_1\chi_2\chi_3=c$ in row one, let $A_j$ be the conditional expectation of $\chi_j$ in its column given the second state. Conditioning the relation written as $\chi_i\chi_j=c\overline{\chi_k}$ gives
$$
 A_i A_j = c\overline{A_k},\qquad
 \|A_i\|_2\|A_j\|_2=\|A_k\|_2.
$$
The norms are all zero or all one. A visible projection $r=\mathbb E_{\eta_u}(\chi\mid x)\ne0$ forces the latter since the second state determines the common $x$. Equality of norms makes every phase a function of the other state. That function is itself exact by the row relation. The single-state sating identity gives the conditional law of the column parameter $v_j$ given the first row parameter as its law given $u_{1,j}$. Therefore transfer applies almost surely for each line with positive conditional occurrence, without imposing that occurrence on the final column law. Countability and reversal give a bijection of all visible lines in the two replicas.

Consequently the projected multiset up to unit scalars is almost surely fixed given $b$. A projection $r\ne0$ has multiplicity $k\le\|r\|^{-2}$ by Bessel applied to $r$ against its $k$ lifts. After orienting the lifts to agree on $r$, the two independent replicas given $x$ have the same unordered list of values. Such a list is determined by $x$. Its sum is then $kr(x)$, of norm $\sqrt{k}$ by orthogonality on the lifted fibre. Sums for distinct projections are orthogonal. This proves $\phi=\sqrt{k}r$ is normalized and that each copy has coefficient $c_f/\sqrt{k}$. The other two slots cost at most one by Cauchy–Schwarz on their matched lists. This yields the bound in §47. For a lower bound $\delta$ on the left hand side, the fibre supremum is at least $\delta/2$ on a set of measure at least $\delta/2$. The positive supremum is attained because the squared coefficients are summable. On that event $k\le 4/\delta^2$.

## Actual equations

For fixed old listed sections let $F$ be their conditional product integral and introduce the new mark $\overline F/|F|$ on $0<|F|<1$, zero elsewhere. Sate a second time with both the new procedures and the old ones. It matters that the old maps to $B$ and the new maps to $U$ have separate lists. The new extension is still admissible for the old category after forgetting the second list. Old satedness for the parameter preserves the old matches. Old satedness for a single state makes the conditional law of the old parameter given the new base equal the old posterior given $u$. Hence the old sections persist in the common list.

If the weighted product has positive limiting integral, all three row lines match on a positive-measure parameter event with nonzero mark. Choose a specified incident old triple at the first position with positive conditional occurrence. The single-cell identity gives positive probability of exactness in this first column as well. Intertwining transfers activity to the other two columns. A listed active line is exact there by the common orthogonal list. Pulling this event back with the absolute mark tests only the three individual indicators on the old column parameter and the mark coordinate. At sampled times these indicators place all three transported lines in **one** exact group at a single old slot. Their product has conditional mean zero or modulus one by independence of pairs. This contradicts the nonzero mark. The strict inequality defining the mark need never be tested by weak convergence of $F$ itself.

### The finite permutations and the table

The joint law of $x$ and the oriented phases, up to permutations within blocks, is fixed given $b$. The lexicographic minimization can use real and imaginary parts of a countable separating list of cylinder moments. Every finite initial condition involves finitely many finite blocks. Compactness realizes all conditions, and measurability follows by testing extension of finite choices to every longer finite list. Two conditionally independent phase arrays given $x$ are in the same compact orbit. Conditional invariance follows first for a countable dense subgroup by uniqueness of disintegration and then for the compact group by continuity. This gives uniformity on the orbit. If an orbit of coordinates in a block has size $d$, its average has norm $1/\sqrt d$ by orthogonality and $1/\sqrt k$ by its conditional expectation. Hence $d=k$.

Transport of the monomial group is defined only up to $K_b$. The finite sum over all copies is unchanged under those permutations, since each block uses the same scalar for each copy. A nonzero monomial class has positive conditional variance. Restrict its finite orbit size and bound that variance below before applying the separated-ratio conditional estimate to centered monomials. Then exhaust these restrictions. This is the no-atom assertion, which applies also to nonzero differences of distinct coordinates.

Two distinct table solutions agreeing at a slot would give an equality of two transported nonzero differences at the remaining slots. For fixed ranks and multiplicities these events are negligible by the no-atom assertion and a finite union. The action of $K_b$ simultaneously on all slots is transitive on each block. Thus any remaining nonempty table has a common multiplicity $k$, exactly $k$ solutions, and the same product on all of them. The normalization is $1/\sqrt k$ after summing.

### Minimality and the matching

For each pair of bounded-multiplicity partner sections take weak star limits of the presence functions on the label bundle. Restrict first to bounded rank and multiplicity in the designated slot. The testing function $|c_f|/\sqrt k$ on this truncation is integrable, and $L^1$ of the full counting bundle is separable. Thus subsequential weak star limits suffice. The tests are nonnegative, so the increasing exhaustion detects exactly the essential union of their positive supports. Constant partners can be omitted by the separated-ratio bound. If one includes them in presence tests, a solution with a nonconstant designated block and a constant partner requires a two-term monomial equality, again negligible on each truncation.

Transport preserves this union by the equation test, even with the $K_b$ ambiguity. Vanishing against all partners forces the conditional mean to be zero by testing constant partners. The other tests then force precisely the active coefficients to be zero. Applying this to bounded functions orthogonal to a sufficient factor forces inclusion of every indicated generator. Removing finite inactive projections in the quantitative bound and exhausting them is justified by homogeneity in the designated slot.

The greedy order by the maximum of ranks and multiplicities has finite initial segments covering each truncation. A conflict within each fixed segment is negligible by the difference argument. Later choices cannot undo its retained matches. For passage to arbitrary inputs one can approximate a single slot at a time with the other slots fixed and bounded. On the matching sum the error is bounded by the omitted fibre coefficient norm times the product of the other two fibre norms. Bessel and base invariance control its integral. This avoids needing uniform sup norm bounds on growing finite phase expansions.

## Four positions

Let $t,t'$ be independent samples and take the two nontrivial ratios $P_j/P_i,P_k/P_i$ from each. For a centered $F$ the relative-square spectral assertion gives
$$
 \sup_{\|G\|_\infty\le1}
 \mathbb E_s\|\mathbb E(T_sF\cdot G\mid U)\|_2^2=o(1).
$$
Indeed each left hand test is bounded by the norm of the averaged translate of $F\otimes\bar F$ in the relative square. On a proper subset either the only centered positions are two from a single pair, or some pair supplies exactly one centered test. In the latter case freeze the other sample to use this uniform bound. A solitary centered test vanishes directly. This proves independence on every proper subset given the base array with marks. Applying preservation to the product over its own base coordinates gives the same assertion given the enlarged parameter.

In the square construction, for proper row and column sets $I,J$, the inner base can be enlarged by the other rows of $I$ when projecting to any one of them. Admissibility follows from proper independence. Satedness for $\mathcal Q$ and $\mathcal Q\vee\mathcal O_J$ gives the product of the row kernels, first unconditionally over the square parameter, then conditional on the corresponding entries in $J$. Reversing conditioning as above gives independent columns in $J$ conditional on the rows in $I$. Partitioning each axis as $2+1+1$ gives the nine-cell hypotheses because any two groups have proper union.

At any singleton, the active space is independent of the grouping by density of products on the other three states. Include every grouping in the common orthogonal family. Equal spans of subsets of this family force identical lists. If $Z_1Z_2=H_{34}$ and $Z_1Z_3=H_{24}$, then $Z_3 H_{34}=Z_2 H_{24}$ depends only on $y_4$ by independence of the other three states. This yields a four-phase product. In the replica argument the norms now satisfy $a_l=\prod_{h\ne l}a_h$, with the same all-zero or all-one conclusion. The sampled-time proof can propagate between any two singleton columns by grouping the other two. These observations give the four-slot table, without requiring an estimate for each ratio joining two different samples. Its blocks need not equal those in §47.

I found no counterexample or necessary change to these deductions under the stated inputs. The conclusions concern absolute conditional error and the specific triangle and ratio procedures. They do not yield a general norm-convergence theorem by themselves.
