# Full-correlation audit and interpolation

Verification worker, 30 December 2026, 15:37 UTC.
The six-page perfect-sums draft agrees with the five drafts
ps-intro, ps-linear, ps-local, ps-conclusion, ps-return up to the
final document closing command. I found no substantive gap.
The interpolation lemma in #237 gives a direct simplification
of the ergodicity step. It supersedes the component argument
sketched in #236.

## Edits using #237

1. In the main theorem and the profinite lemma remove ergodicity.
   Insert #237 before the profinite lemma. At the point in the
   profinite proof where every
   \((1+R_r)X(t_r)\) is known invariant, apply #237 to \(Z=X\)
   with \(\kappa=0\). Integer multiplication now gives the
   conclusion immediately at every prime power dividing the
   reduced denominator. This replaces the two paragraphs beginning
   with the eigenfunction assertion.
2. In Section 4, once
   \((R_d-1)(1+R_r)Z(t_r)=0\) is established, use #237 again
   with \(\kappa=z+\kappa_0\). This gives the displayed exact
   identity at every ratio. At \(r=1\) it gives \(\kappa_0=0\).
   At \(r=2\) multiply by three to obtain \(2z=3z\).
   Thus \(z=0\). This replaces both the eigenfunction and
   triangle arguments. The classification and its converse then
   follow exactly as before.
3. Delete the comment about ergodic decomposition at the end of
   Section 4 and the initial use of components in the return
   theorem. Use the global constants and eigenfunctions directly.
   The scalar return argument itself is unchanged.


## Checks on the original proof

* The alternating signs at the four edges give
  \(X_L(1)+P_L\) at both row and column. Comparing the two
  adjacent increments of rows \(0,1,2\) is legitimate because
  the column increment can be chosen one and all fixed linear
  forms can be made positive at once. The proportional-forms
  argument uses the two intermediate sums \(B+Z\) and
  \((B+E)/2+Z\). Consequently no division in the circle is
  needed in the midpoint step.
* Writing \(W=F_2-2F\) and \(F_h=hF+(h-1)W+c_h\), commuting the
  maps at \(2,h\) gives \(b_h=W_h-W=c_{2h}-2c_h\) and
  \(b_h+c_h=(h-1)b_2\). Hence \(F+W+b_2\) has the indicated
  positive dilation law. In the inverse action conjugating both
  weights changes \(H\) to \(-H\) and the ratio to the reciprocal.
  The identities \((m+n)u=m-n\) and
  \((1/m+1/n)u=1/n-1/m\) cancel the two scaling terms with
  the stated signs. The residual value at one is
  \(R_r\delta(\xi'(1)-H')+\delta(\xi'(1)+H')=z\).
* In the first profinite elimination the integer combination is
  \(lt+l(b-a)t_s=lb\). To obtain \(1/p^k\) modulo integers,
  clear any other prime factors of the denominator of \(lb\)
  and invert the remaining numerator modulo \(p^k\).
  The choice of \(d'\) has \(b-d'=(c-a)(T-b)/(T-c)>0\);
  the ratio is a unit at \(p\). In passing to \(w\), all four
  denominators \(h+(1-h)a\) and its analogues are units, and
  their balanced product cancels. The cross ratio changes
  strictly on the chosen interval, so the quotient of the two
  rational functions really is nonconstant linear fractional.
* The two reflections give \(4F=0\) for the invariant
  difference \(F\). Going up two levels is sufficient even
  at two. For the second prime-power argument the choice of
  \(l/d\) can still be made if \(d\) has nonzero \(p\)-valuation.
  The congruence conditions concern that quotient, so weak
  approximation applies. The resulting finite-group error
  is an invertible multiple in the \(p\)-primary group.
  Its vanishing in probability transfers to each prescribed
  residue because the denominator has exact valuation \(k\)
  there and one may impose that \(n\) is a unit.
* In the normal form at ratios \(r=1\bmod4\), the dyadic
  correction vanishes already at precision one by the
  reflection calculation at precision two. The odd part
  gives \(-c(u/2)\), so the constant phase in the final
  formula uses the sign \(+c/2\). The grid estimate for
  nonstructured characters follows from the rational pole
  estimate with \(u=1-2/(1+r)\), whose pole coefficient
  is \(-2\lambda\).

