# Review of the exact prime level, moving tests and example

30 December 2026, 07:53 UTC

I checked these four additions as a continuation of the prime-orbit lifting audit. I found no further mathematical gap. One sentence in the illustrative paragraph after the individual test can be made more explicit.

## Unit level

For an open subgroup $H$ of the compact units, integration of the squared difference over $H$ is exactly twice the squared distance to the $H$-invariant subspace. The cocycle class condition gives decay for each fixed translate, so dominated convergence suffices without any measurable choices of transfers in the group parameter. Finite-dimensional approximation near the identity and finitely many unit translates give a compact orbit under the twisted representation. Taking an eigenfunction and then raising it to the common root exponent leaves an ordinary eigenfunction. Its prime-to-$p$ character component has a character root of the desired degree. Absorbing this in the eigenfunction gives the required bounded $p$-power orders for both factors.

On a fixed chart the exponents $\alpha,\beta$ are integral after multiplication by $p^j$ and at least one is a unit. Freezing $u^2$ on one residue class of $U$ with nonzero limiting integral is enough to pass to an unrestricted weak limit of the product of the two circle cocycles with these fixed exponents. The limit transforms by a circle coboundary relation with constant positive modulus, and the additional unit exponent can be cancelled because the classes are killed by $p^l$. In the four-pair argument the coefficients remain fixed on the selected local ratio class. The resulting additive map vanishes on the smaller ball by the same exponent bound. Lifting the eigenfunction and constant homomorphism back under the specified character gives a residual in $p^j\mathbb Z_p$, as asserted. Escape of the scalar homomorphism term and continuity in measure at bounded displacement give the converse.

## Moving tests and module

After passage to a subsequential law, the product of the transfer phase and displacement coefficient is a weak-star limit of functions depending only on the state $P_u z$. The support of that state has the same restricted measure because $W_j$ is unit invariant. This proves the closed-subspace step. Multiplication by the moving profiles is allowed because they converge strongly in the displayed $L^1$ space. Products of opposite profiles then test the entire $L^1$ space of that state. The signed test keeps the charts together before projection.

At the end of the moving test section, the phrase “if the phase is identically one” should mean the original phase on the entire invariant part at every sample. If it is read only as an assertion about $H$ on the surviving chart domains, signals outside those domains are uncontrolled. One can explicitly require full chart domains there or say that the original phases are one before discarding anything.

The module argument correctly passes the phase identities to weak limits **before** taking moduli. Multiplication by $c_n=1+p^n/d$ preserves the level and tends to one locally. The labels $v,c_n v$ generate $v/d$ by Bézout because $(d,p)=1$. For the rational span, bounded ambiguity under a fixed rescaling of the homomorphism changes no finite mass. On a chart the bound is uniform in samples at each base point, and truncating it allows the comparison of compact ball indicators before taking limits. The comparison is valid for each fixed group element and deterministic kernel limit. Substituting the chart shift after fixing the parameter and integrating by Fubini therefore introduces no uncountable intersection of conull sets. Finally $p^n z$ reaches the required level for every fixed chart and almost every $z$ in the union of levels. The rescaled characters then converge to one on the whole finite displacement part. This proves the two span inclusions without asserting division by $p$ in the actual least factor.

## The rank-one obstruction

The character construction allows simultaneous approximation on any given finite list and arbitrarily high conductor. Indeed quotients of convergent subsequences have increasing order by the unequal primary orders of their factors. The chosen powers $q_n$ are available from the unbounded image size on a fixed open subgroup. The indicator differences telescope almost everywhere at all countably many times. On the selected sequence the summable tail cannot mask the three distinct residues, ruling out the constant-times-coboundary form by continuity in measure.

In the affine example the pulled-back translation equals $\iota_3(vq^2w^2 B_{q^\circ}(w))$. The slice discrepancy at a nonintegral label is ruled out by raising to an integer power reducing to the forbidden cubic character and inverting the unit coefficient modulo three. At integral labels the phase is identically one because the minimum valuation of the two legs is zero at three. Nonzero labels have stabilizer exactly the signs, and the two opposite points recover the local squares and the retained initial label. This yields signed minimality by testing the finite rectangles and restricting to leg-unit charts as indicated.

## Source at 07:54 UTC

```text
7c3de4658a7765d00fdc78419c99ea39f139136c11f646b750abc16eb621a9bb  exploration/lead-dec30/prime-level.tex
6d9b3bb99eabeedf50aa383d47f9e44f41812b85f30b3894076dbd05444ade97  exploration/lead-dec30/prime-orbits.tex
849fc1e1bc5fe7139decdae2e260f1066f8d575e610eda1e0a50825bab852de2  exploration/lead-dec30/prime-factor.tex
d1e37aac456ded2f91080b08ee7e072a329cccd8633a743a6d34c9e5860398b5  exploration/lead-dec30/prime-example.tex
```
