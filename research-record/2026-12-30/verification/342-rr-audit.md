# Audit of the marked affine lift

30 December 2026, 19:06 UTC. This checks the steps in notes 340–341
and the proposed last step for the square-coefficient recurrence.
The results are conditional on the companion inverse theorems.

## What is used of the canonical model

The canonical-factor assertion of [N], Theorem 84.1, supplies more
than a compact quotient separately at each point. Its proof uses
Proposition 48.2. In the resulting measurable model the ambiguity
group acts by permutations of the oriented visible copies in each
finite block. Their monomial classes generate the countable group
\(M_b\). A time map on the coordinate space is well defined modulo
ambiguity, conjugates the ambiguity groups, and respects composition
modulo ambiguity. The maps of the monomial classes are invertible.
The compact orbit space and its conditional law are those of the
quadratic factor. These properties are recalled together at the
beginning of [S], §7, under “The canonical data”.

* A translation fixing all classes fixes every visible copy. Indeed its
  action on the given monomial is scalar, the group average is a nonzero
  function on that orbit, and averaging is invariant under the translation.
  Equivalently one can divide out pure translations first. Their
  annihilator has torsion quotient because every monomial has finite
  orbit. No finite index is required.
* For the marks it is crucial to transport indices by \(q^{-2} h(q,b)\)
  on the rationalization. The point on the compact dual still moves by
  the original affine map. An ambiguity acts on indices without any
  normalization. Rational scalar multiplication commutes with these
  permutations, so both compositions involve exactly the same ambiguity
  element. Freeness of marks on each fibre gives a genuine affine bundle
  without any choice of a measurable affine splitting of the original
  transport cocycle.
* The stationarity approximation is done on the raw mark space one
  time at a time. There is no requirement that these chosen raw lifts
  form an action. For each time the lift preserves measure and sends
  quotient-measurable functions onto quotient-measurable functions,
  hence commutes with the quotient projection. Tightness up to
  ambiguity suffices since the finitely many target orbits can be
  truncated in the time-independent initial marginal.

The ordinary-characteristic assertion of [N], Theorem 101.1 applies
first on \(X\) and only then are all three projected functions pulled
to \(X'\). For prescribed rational offsets use the functions translated
by those fixed offsets before projecting. The claim concerns the
averaged error. Domination of a new average after fixing its parameters
suffices, and no uniform bound over all later parameter choices is
needed.

## Alignment and stationary descent

Every positive partial graph in the full rationalized counting bundle
has nonzero pretentious projection. Indeed its leg-ratio transport hits
a fixed list with positive averaged measure by tightness, while on the
orthogonal complement the average goes to zero weakly by the scalar
ratio estimate. Thus [N], Lemma 116.1 applies. Its proof requires only
this support property. The same applies after the second mark layer.
A finite-measure set with pretentious indicator containing all but a
small part of a graph may have arbitrarily large fibre counts. Bound
the measure of the union of the approximating translated sets first
and then truncate its counts. In this way the candidate lists for
ordinary alignment may depend on \(N\), but their sizes are bounded
independently of \(N\), and the vanishing single-value bound for \(s^2\)
applies.

For use of [S], §7 and [I], a new appeal to a canonical realization
of \(X'\) is unnecessary. In the genuinely affine system, \(k=1\),
every actual character is admissible, and the coefficient formula
of [S], Theorem 7.1(i), follows from alignment
directly. The scalar phases define \(U_q\) modulo the annihilator
of \(I_y=\{u\in\mathbb Q:uv\in M_b\}\), exactly as there. The
depth bound of [N], (248), follows in this case from the same
leg-ratio transport and the fact that each rationalized section has
some integer multiple in the original group. One can use the whole
counting bundle in that formula. If one instead uses the active
domain of [N], §82, its complement contributes zero by the same
positive-operator drift argument on the counting bundle. For any
invariant restriction, full pretentious support and the stationary
tower of [S], §6 persist. No convergence of the original signed
averages is assumed.

## The finite-exception counting factor

In [K], §3 the second-ratio unitaries yield the norm test on every
unitary representation, also for infinite invariant measure. The
passage through fibre counts in note 341 is in \(L^1\) before
truncation. This avoids requiring square-integrability of the counts.
The old finite-exception factor may acquire new measurable sets after
adjoining marks. Its support on the counting extension is, however,
the full inverse image of its former support. To see the nontrivial
inclusion first take the absolute value in the new spectral space
and project it down. Projection is by probability kernels even if
the total measure is infinite. Each rank in an old atom is invariant,
as the old atoms and all their labels are transported bijectively.
Intersecting each lifted atom graph with a rank thus gives a new
graph in the spectral factor. A new atom has at most one preimage
in any fibre because these single graphs cover. The counting lemma
then says it has exactly one almost everywhere. Addition, scalar
multiplication and actuality descend by the norm test, with the
fixed-prime unit property needed for actuality. In particular
a common cell for finitely many graphs may be cut further by all
their addition and equality relations.

## The proposed final joining argument

Suppose the joining has the relatively independent base law over
\(\mathcal F(R)\), and each of a countable family of unit tests
\(f_i\) on partial graphs has the exact identity
\[
 f_i(x_1)^A f_i(x_2)^B f_i(x_3)^{-C}=1
\]
on that cell. The identity for a product follows by multiplication.
This does not require showing that the analytic class of surviving
labels is a subgroup. If a product has zero label, it is a unit
function \(g\) of \(R\). Relative independence forces each of
\(g^A,g^B,g^C\) to be constant on the conditional fibre by fixing
the other two entries. Since \(\gcd(A,B,C)=1\), Bézout makes
\(g\) measurable over \(\mathcal F(R)\). Thus all scalar relations
among these coordinates descend. Equivalently, the conditional
joint law of a finite tuple of these tests at one point is Haar
on a single coset with direction the dual of the group generated
by its labels. This follows by computing Fourier coefficients,
including the zero-label products just treated.

For three products with frequency labels \(v_1,v_2,v_3\) in this
generated group, normalized alignment and finite-exception graph
rigidity leave only \((v_1,v_2,v_3)=(Aw,Bw,-Cw)\) in a common
fibre. The common \(w\) is in the generated group, because an
integer linear combination of \(A,B,-C\) is one. Take that same
combination of the products, then the identity above for this
combined test evaluates the three-slot Fourier integral up to
the known base scalars. This checks the sufficiency of the
identities even when the original groups are not divisible and
\(A,B,C\) separately have nontrivial divisors. The multiplicity-one
lemma is used to view each test as an actual character times a
base coefficient, with an actual shared graph over the finite-
exception factor.

For the input step, all frequencies must be tested on a common
corrected space, with the same transfers. On a graph supporting
a unit test, \(h\in I_y\) implies \(nh\in I_y\) for every integer
\(n\), and the lifted profile at \(nh\) for its \(n\)-th power
is exactly the \(n\)-th power of the original profile, by
multiplicativity of the phases. The product lemma of the proposed
semigroup section then gives rigidity at \(nh\). This direction
requires no division of an admissible label or of a rigid vector.
For the full proof it remains essential to establish that the
semigroup projection takes the pretentious part of \(J_h\) back
into \(J_h\), and that the joining inserts those projections with
the required simultaneous choices of slopes.
