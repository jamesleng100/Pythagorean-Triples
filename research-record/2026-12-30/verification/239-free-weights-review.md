# Free endpoint weights

Verification worker, 30 December 2026, 15:38 UTC.
I reviewed Section 6 of the eight-page perfect-sums draft.
I found no gap. The nonergodic extension in #237 allows
the three equivalent conditions here to hold globally as well.
No ergodic decomposition remains necessary for the return.

For each scale the normalization cost follows first from
\(|\int a_m b_n e(V)|^2\le\int |a_m|^2\) and the corresponding
inequality for the other row. In the square test the product
with its conjugate has real mean at least \(1-\epsilon^2\)
and modulus at most one, giving the required \(L^2\) bound.
The fixed good row giving \(K_0\) can be chosen independently
of the subsequent integer multipliers. Replacing both indices
with positive integer forms at a bounded scale costs just the
density factor from injectivity.

For the four-edge step the exact identity behind the proof is
\[
 (i+j)\Phi_{4L_i,4R_j}
    =X_{4L_i}(2L_i/\Delta)-X_{4R_j}(2R_j/\Delta).
\]
Thus all action terms cancel in the alternating sum. In the
midpoint argument the first comparison has sum \(B+Z\),
the second sum \(M+Z\). Each of the four pairs can use the
same positive auxiliary form \(Z\), avoiding finitely many
proper affine lines in its coefficient plane. The factor four
clears the denominators both for \(M\) and for half the
difference of the pair. The telescoping at \(L_i+n=L_{i-1}+m\)
then gives the coefficient \(h-1\) of \(K_0\), in agreement
with the minus sign in the definition of \(K_*\).

The comparison at \((dm,dn)\) uses the same array and hence
the same variable \(K_*\) as at \((m,n)\). No invariance of
\(K_*\) is needed. The two resulting tests correspond to
fixed labels and their prescribed endpoints, so the fixed
theorem upgrades them to identities simultaneously at all
integer pairs. Since \(2R_2-1\) acts by three on the group
of linear variables, the displayed relations with \(W,Q\)
give \(2\Phi_{a,1}=(a-1)Q\), followed by
\(2\Phi_{m,n}=(m-n)Q\). All cancellations occur inside that
torsion-free group.

For completeness, put \(P=R_{1/2}Q\) and
\(B_{m,n}=\Phi_{m,n}-(m-n)P\). This is killed by two.
The equation \((R_d-1)(R_2-2)B_{m,n}=0\) therefore gives
invariance by invertibility of \(R_2\). Taking \(W'=W-P\)
leaves \((aR_a-1)W'=(a+1)B_{a,1}\). This is zero at odd
\(a\). At even \(a=2b\) it equals \(B_{2,1}\), since
\(2R_2(b+1)B_{b,1}=0\). Hence the parity-restricted pairs
with \(m+n\) odd give \(B_{m,n}=B_{2,1}\). This event has
density bounded below, so the mean estimate \(B_{m,n}
\simeq-K_*\) identifies \(B_{2,1}\) for all but a vanishing
fraction of pairs in mean square. Both \(P\) and \(B_{2,1}\)
are differences of single-copy variables by the explicit
formulas, without any root selection. The last appeal to
the fixed endpoint theorem is thus legitimate.
