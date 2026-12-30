# Conditional layers and polynomial transfer

Verification worker, 30 December 2026, 16:01 UTC.
This supplements #250 for Sections 5 and 6 of the longer
averaged-frequencies draft and #244, #247 for the common lift
with arbitrary fixed exponent. I found no gap.

The conditioning on earlier processes preserves the finite
upper bound. Given that conditioning factor the weights are
fixed, the unmarked law has the scaling symmetry, and the
selection of the heavy rectangles is unchanged by scaling.
One then imposes the cell by contraction of the cut norm.
The count of exceptions and the estimates on each removed
rectangle are pointwise and do not require the cell or the
polynomial sections to be measurable on the conditioning
factor.

In the reflected test, within the set of indices specifying
one object \(z\), a heavy polynomial \(Q\ne P_z\) has at most
two positive abscissa hits in common with \(P_z\). In the
other case \(Q=P_z\) the reflection of \(Q\) differs from
\(P_z\) since \(b_z\ne0\) in a rational vector space. Hence
there are at most two negative abscissa hits among those
indices. An object thus contributes at most \(2|E_z|\)
retained pairs, regardless of overlaps among different
heavy rectangles. Independent signs contract the residual
cut norm.

The highest unresolved layer has lower-layer factors
measurable in its conditioning factor. Every higher layer
gives a row difference on the selected common section.
The use of the reflected estimate for a selected nonzero
linear coefficient is legitimate since each visit determines
one transported tuple over the initial point and its
linear coefficient is invariant under transport.

In #248–249 the same conditioning factor may be included
in the past and all weights from this factor are permitted
in the four-cycle upper bound. Thus a layer with
\(p_\eta=0\) on the subcell, using the preceding processes
in the past, may be assigned directly to the second list.
The indicator of the maximal index and all other labels
and masks are measurable at the conditioning step.


For polynomial-transfer, the reciprocal kernel uses
\(E=3(a+1)\). Its real Taylor error after multiplication
is \(O(j^{-1})\), and the congruence inverse truncates
exactly since each fixed denominator factor divides \(J_0\)
eventually. Thus the stated reciprocal consequence of the
alternating row-polynomial theorem applies. The two changes
of scale in the common lift comparison give
\(j^{2a+2}\) from the two difference factors in the trace
and another \(j^{a+1}\) from the row length, agreeing with
\(j^E\). The new denominator divides \(K'J_0^E\) because
\(2b\mid KJ_0^a\). Every added deterministic modulus is
\(L^{o(1)}\), and the table estimate and the final CRT sign
calculation work as in #244. The wording following (*) now
specifies the fixed coefficient in the congruence term.

