# Review of the square-coefficient joining

30 December 2026, 19:11 UTC. I reviewed the following source snapshots in `exploration/lead-dec30/`, identified by SHA-256 prefixes.

| Source | Prefix |
|---|---|
| `rr-setup.tex` | cf52ea0f |
| `rr-angular.tex` | f2739afc |
| `rr-insertion.tex` | d00958a3 |
| `rr-evaluation.tex` | d424d4f1 |
| `rr-semigroup.tex` | ff64086a |

I found no new gap in these sections, conditional on the stated inverse and descent inputs. My check is of how those inputs are applied. It does not independently verify the full sequence of earlier research drafts.

## Corrected inputs and comparison

Write $U_h^* f=J_h(e_h(\mathcal B)F_h f)$ here for the unprojected corrected coefficient. At a rational time $q$, $T_q y\in D_h$ is equivalent to $y\in D_{q^2h}$. The affine pullback gives $F_{q^2h}(T_q f)=e_h(U_q)T_q F_h f$ there. In the compact transport, $\mathcal V'_q$ cancels and $U_q=\mathcal B\circ T_q-q^2\mathcal B+\pi(\mathcal V_q+R_q)$ modulo the arrival group. Consequently
\[
 U_{q^2h}^*(T_q f)=e_h(\mathcal V'_q)T_q U_h^* f.
\]
The lower multiplier and its adjoint preserve the pretentious subspace. This gives the claimed normalization with $q=1/\alpha$ and $q=1/\beta$. The descent in [S] §§6–7 uses the stationary tower, full support and the admissible lattice. For the marked model the direct alignment estimate supplies its fibre expansion. Neither [S] nor [I] requires a fresh component selection at each coefficient frequency here.

The weighted assertion needs the proof of [I] §4, beyond its unweighted theorem statement. The global diffuse error vanishes in mean square. For a finite sum of cosets the terms with a nontrivial moving coset vanish against a continuous slope weight by the weighted cancellation there, after approximating the coefficient on the limiting slope space in $L^1$. The third coset is determined by the moving pair. Approximation one slot at a time extends the identity, and continuity sets follow by boundedness. This justifies the cited use.

## Reference and phase

[I] §3 supplies convergence in probability on the first copy after fixing the reference. It suffices to have this for the relative shifts with inverses and for the adelic difference. No pointwise convergence of the chosen reference slopes is needed. Choose the reference limiting value at a typical slope in the common good set with data in the support, as in that section. The two rational rescalings add $A C_{1/\alpha}\circ S_{s/q^0}$ and $B C_{1/\beta}\circ S_{t/q^0}$ to $C\Gamma$. A fixed adelic-valued function composed with strongly convergent shifts with inverses converges in local measure, by finite-window truncation and simple approximation. This proves the comparison at the required strength. The weak limit can be tested on the resulting fixed product separately at every limiting slope.

## Simultaneous insertion

At an odd prime with both legs units, the slope is a unit and $1+\theta_p^2$ is a unit. Both derivatives $s'$ and $t'$ are nonzero there. The new charts near $s=0,t=1$ and $s=1,t=0$ have invertible derivatives in the chosen leg. Each fixed finite prime change is nonsingular. A countable intersection covers all positive finite valuation patterns.

For a first-leg change the residual scalar after subtracting the new two leg translations is precisely
\[
 B(u^2-1)\,C_{X_2/X_1}\circ S_{X_1}
\]
by $A(z^2-1)X_1^2+B(u^2-1)X_2^2=0$. The state and the ratio in this residual are independent of the choice of $z$ at the fixed old slope. Late unit integrality therefore removes the residual uniformly, after replacing the second input and testing against its squared modulus. This avoids any assertion of norm compactness for the first input. The second-leg calculation uses the inverse ratio and the same tail bound.

For a finite test list the semigroup acts by simultaneous block-diagonal operators, including repeated frequencies. Its fixed space is the direct sum by the uniform norm criterion. The minimum-norm argument gives one common convex approximation to the whole projected list. Inserting separate arbitrary convex approximations for each entry would be insufficient. The first projection is deterministic by the tail zero-one law. Hence its inputs can be held fixed on a conull set for the second operation, using nonsingularity once more. Separate weak continuity suffices at both stages.

## Removing the common denominator

The common factor $k$ is a pure valuation idèle. It keeps all three altered times integral and avoids changing the sample integral because $\sum H_i d_i^2=0$. The identity $V_{zu}^l=e_l((z^2-1)C_u)V_u^lV_z^l$ uses the displayed order. Its extra multiplier tends strongly to one locally on every fixed vector since $z^2-1$ is integral everywhere finite and zero at infinity. This argument applies after first replacing $V_z^l f$ by $f$.

For the probability estimate, at fixed head level $j$ the upper bound $O_j(p^{-2})$ on meeting the independent exceptional set permits dominated convergence in the prime sum. The limiting bound $O(p^{-2})$ is independent of $j$ by the product law off the head. This gives $O(1/j)$ in precisely the stated order. At the third time only the product of the first two rigid functions needs to be rigid. The final phase cancellation and orthogonal projection then work for an arbitrary third input.

The common convex hull and fixed marginals give simultaneous joinings on countable dense test families. On the zero label all corrections can be trivial. Thus a constant in one slot indeed computes the relatively independent pair law over the finite-exception factor.

