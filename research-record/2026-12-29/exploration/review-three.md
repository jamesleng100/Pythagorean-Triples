# Referee notes on the three-colour argument

I read the core draft from the status section through the lower triangular
mean corollary. I found a correction in the exposition of the parameter-box
theorem and a stronger route through the infinite-group argument. The latter
gives an explicit circle and a universal phase. I did not find a fatal gap in
the three-colour deduction in this pass. This is a mathematical review of a
research draft. The checks below do not formally verify the argument or
reprove the external analytic theorems.

## A correction in the parameter-box section

The sentence following the statement of the box theorem should use
\[
       \ell(a/s)=as[1/s]b,\qquad [s]b=s^2 b,
\]
for \(s\) smooth. The earlier expression \(a[1/s]b\) can fail already at
\(1/1=2/2\) in \(\mathbb Q\) with the square action and \(b=1\).
To compare two fractions \(a/s,c/d\), apply the automorphism \([sd]\)
to the two values. This gives \(asd^2 b,cds^2 b\), equal if \(ad=cs\).
Using common denominators now proves additivity. Covariance follows from
the rule for \(b\). No assertion in the three-colour contradiction uses
this paragraph.

## An alternative proof and strengthening of the infinite case

Here is a way to remove the phase descent in the last section. Keep the
notation of the Haar coset lemma. Suppose all three generated dual groups
are infinite. Then they are infinite cyclic, and after affine
identifications every \(f_i\) is the equal-thirds colouring of the circle.
More precisely the normalized projection of \(f_i\) onto its largest
Fourier line is unique. The three normalized projections have product
\(-1\) on the coset.

Start from the proof's identification \(J=\widehat L\) and
\(y_1+y_2+y_3=t\). To check that identification, the Fourier series of
\(g_i=\mathbb E(f_jf_k\mid y_i)\) has absolute sum at most one. A
discontinuity in the sense of two essential colour closures forces \(g_i\)
to attain a vertex of the triangle, and hence forces equality. The two
other supports are therefore matched in full. Repeating this at each
position gives surjective coordinate projections of \(L\) by generation.
The projections are injective by pair independence. This justifies the
identification using Pontryagin duality.

Choose \(x_0,y_0\in J\) in two essential colour closures for \(f_1,f_2\)
respectively. Put \(z_0=t-x_0-y_0\). The convolution vertex argument gives
cube roots \(v,w\) such that for almost every \(r\)
\[
 f_2(y_0+r) f_3(z_0-r)=v,\qquad
 f_1(x_0+r) f_3(z_0-r)=w .
\]
The exceptional null sets on these two slices cause no problem. The
convolution has a continuous representative given by its integral at
every point, and an average of unit phases of modulus one is constant
almost everywhere. Thus
\[
 A(r)=v f_1(x_0+r)=w f_2(y_0+r),\qquad
 f_3(z_0-r)=vw\,\overline{A(r)} .
\]
The forbidden product says
\(A(r)A(s)\overline{A(r+s)}\ne1\) for Haar-almost every \((r,s)\).

Write \(e(t)=\exp(2\pi it)\) and \(A(r)=e(a(r)/3)\), using integer
representatives \(a(r)\). Lift \(a(r)+a(s)-a(r+s)\) modulo three to
\(D(r,s)\in\{1,2\}\) almost everywhere. The decisive observation is that
\[
 D(r,s)+D(r+s,h)=D(r,s+h)+D(s,h)
\]
holds as an integer identity almost everywhere. Each sum belongs to
\(\{2,3,4\}\), so agreement modulo three suffices. All four pair maps
send Haar measure on the cube to Haar measure on the square.
Integration in \(h\) yields
\[
 D(r,s)=\phi(r)+\phi(s)-\phi(r+s),\quad
 \phi(r)=\int D(r,h)\,dh\in[1,2].
\]
Consequently \(\chi=e((a-\phi)/3)\) agrees almost everywhere with a
continuous character of \(J\). For a direct verification, choose any
nonzero Fourier coefficient of \(\chi\) at a character \(\gamma\).
Integrating \(\chi(r+s)=\chi(r)\chi(s)\) against
\(\overline{\gamma(s)}\) gives \(\chi(r)=\gamma(r)\) almost everywhere.

If \(\chi\) has finite image, its kernel is open of positive Haar
measure. For almost every \(r\) in the kernel, \(\phi(r)\) is an integer,
so the definition of \(\phi\) as an average of two possible endpoints
forces \(D(r,s)=\phi(r)\) almost everywhere in \(s\). Then
\(A(r+s)=\chi(r)A(s)=A(s)\). Averaging over the kernel shows that \(A\)
has a continuous representative factoring through the finite quotient,
contrary to the infinite generated support. Thus \(\chi\) has infinite
image, necessarily the entire circle.

Let \(e(\theta(r))=\chi(r)\) with \(0\le\theta<1\). The relation
\(a-\phi=3\theta\bmod 3\) determines \(a\bmod 3\) uniquely away from
the three endpoints, which have Haar measure zero. Explicitly
\[
     A(r)=q(\theta(r)),\qquad
     q(u)=\omega^{2+\lfloor3u\rfloor}\quad(0\le u<1).
\]
As the Fourier support generates, the character \(\chi\) generates
\(\widehat J\). Moreover
\[
     \widehat q(1)=3\omega^2\int_0^{1/3}e(-u)\,du
          =-\frac{3\sqrt3}{2\pi}.
\]
Its magnitude exceeds \(1/\sqrt2\), so no second coefficient attains
this maximum by Parseval. At \((x_0+r,y_0+s,z_0-r-s)\) the normalized
projections of the original three tests are therefore
\[
 -\overline v\chi(r),\qquad -\overline w\chi(s),\qquad
 -vw\,\overline{\chi(r+s)} .
\]
Their product is \(-1\). All these projections are intrinsic to the
original tests and lines. The shifts used in the proof require no
measurable selection over families of groups.

For the final argument on \(Y\), take \(W_0\) to be the **negative** of
the normalized projection onto the unique largest line of the colour on
each fibre. The common enumeration ensures measurability. The mean over
each fibre is zero and \(W_0\) has product one on the ordinary joining.
The asymptotic equality theorem gives the same contradiction as in the
draft. No conditional choice of the product phase or its cube root is
needed.

This proof uses three colours twice, once for the reduction to a forbidden
product and once to lift the two possible defects to an integer cocycle.
For \(d\ge 4\), the sums of two values in \(\{1,\dots,d-1\}\) can differ
by \(d\). Even a forbidden zero defect modulo \(d\) would need another
argument.

### A finite stress test

The unique largest line need not exist in the finite part of the same
lemma. On \(J=\mathbb F_3^2\), write \(s=x+y\), \(u=x-y\) and
\(a(x,y)=s-u^2\). On the coset \(z_1+z_2+z_3=0\), put
\[
 f_1=f_2=\omega^a,\qquad f_3=\omega^{a+1}.
\]
Each test is balanced by the independent \(s\)-coordinate. Writing
\(u,v\) for the first two differences, the exponent sum is
\[
 1-u^2-v^2-(u+v)^2=1+(u-v)^2\ne0\quad\text{in }\mathbb F_3.
\]
The support is the set of three characters
\(\omega^{s+ju}\), \(j=0,1,2\), which generates the dual. Each
coefficient has magnitude \(1/\sqrt3\), by summing the three values
of \(\omega^{-u^2-ju}\). At every fixed cell both allowed products
occur, so no convolution reaches a vertex. The separate finite-label
obstruction is doing substantive work.

## Detailed checks of antecedents

### Arithmetic and spectral input

* The parameters of [Leng's Theorem 3.1](https://arxiv.org/pdf/2609.34676)
  are simultaneous for the three pairs. The reduction to signs is a
  separate step. [Wesley's Lemma 3](https://arxiv.org/pdf/2609.39063)
  uses 68 primitive triples, 1068 matrix indices, and the sign-product
  sum \(-1\). On \(d\ge3\) colours the proposed local mixture is valid.
  An individual pair has equality probability \((3/d)/3=1/d\), and
  exchangeability under relabelling gives uniformity for unequal pairs.
  This tests only the pair relaxation.
* I checked the rotation by expanding \(2(A_t+sdB)(sA_t-dB)\) and the
  difference of the squares, with the common denominator
  \(2d(1+s^2)\). The reflected shifts in units of \(1/46800\) are
  \(H=(1404,375,1040,2880)\) and \(H'=(2496,2160,585,500)\).
  Their sums are 5699 and 5741. The extreme coefficients of the
  difference of Laurent polynomials are both \(-1\).
  The degree bound \(11482(12+15+20)=539654\) is consistent.
* The universal group-ring proof needs an integral recurrence. The
  quotient by all \(R(w^j)\) is a finitely generated abelian group
  because the leading and constant coefficients are units. The
  rationalized shift is invertible and each eigenvalue has at most
  \(\deg R\) distinct powers. The \(k\)th power of \(w^{k!}-1\)
  therefore belongs to the finite torsion subgroup. Taking a multiple
  of the shift order there gives the claimed \((k+1)\)st power
  identity. No division in the target is hidden in interpolation.
  Multiadditive maps factor through
  \(\mathbb Q^{\otimes_{\mathbb Z} k}\simeq\mathbb Q\), so the top
  difference can be removed by dividing the argument by \(k!\).
* For transfer, identities with constant indices can be checked one at a
  time. There are finitely many zeros and poles to avoid in each formal
  derivation, with \(O(N)\) exceptional pairs per nonzero polynomial.
  Clearing denominators and sorting the absolute values of a fixed
  independent pair of forms has multiplicity at most eight. The metric
  error is unchanged by the common dilation, even if that dilation
  varies with the sampled pair. The finite height proof needs the
  stronger denominator assertion for the forward differences. Its only
  variable denominators are powers of \(u,v\) after using the unit
  recurrence in the two indicated directions. Specializing from a
  fixed finite list of ratios suffices.
* The box proof's reflected parameters \((p+m)/2,(p-m)/2\) interchange
  the legs up to a factor \(1/2\). Commuting the new dilation with
  \(2,3\) gives the coprime multipliers 3 and 8. The choice \(d=1,3\)
  in the later step lets 5 divide the hypotenuse, hence all its prime
  factors are below \(N^2/2\) for large \(N\). The prime-corner
  example has commuting shears. I ran both existing scripts in
  [checks](../../../checks/), including the prime sweep through \(10^6\).
* [Frantzikinakis, Proposition 5.4(iii) and Corollary 5.5](https://arxiv.org/pdf/2503.15175)
  apply to general multiplicative actions. Lipschitz truncation
  preserves the approximation because one may truncate both the test
  and the approximating vector. Twisting by an independent circle
  commutes with taking the spectral projection onto a coset in the
  stated sense. This gives the bounded algebra and density needed for
  the factor \(\mathcal H\).
* [Frantzikinakis, Klurman and Moreira, Theorem 3.1](https://arxiv.org/pdf/2407.08360)
  allows even extensions, an aperiodic phase on a linear form
  independent of each other form, one irreducible quadratic, and a
  convex homogeneous cone on the shifted grid. The separated-ratio
  hypothesis supplies the first power of the aperiodic test after
  cancellation. A constant test on an auxiliary norm handles the
  all-linear case. In the scalar three-phase average the product-one
  constraint guarantees a nonpretentious phase on a split form.
* The small-prime variance uses total variation \(O(pp'/N)\) per
  distinct pair and the number of primes up to \(N^{1/10}\) bounded
  by \(N^{1/10}\). The large-prime lattice count for the norm form is
  \(O_{Q,a,b}((1+N/\sqrt p)^2)\), which is \(O_{Q,a,b}(N^2/p)\)
  on the possible range. The grid-dependent large-prime constant
  disappears in the innermost limit. The two tail estimates therefore
  have the required order of quantifiers. For the cell argument,
  factorial moduli eventually fix the finitely many bounded valuations
  and character residues. The two ends of the slope interval have
  arbitrarily small mass. Each scalar cell variance is bounded by one,
  so reverse Fatou applies to the spectral integral.
* In the weighted limits the first small part is \(q_1\) even at
  \(p=2\), since \(2v/q_1\equiv1\bmod q_1\). The second small part
  is \(q_2\), and \(P_2/q_2\equiv q_2^{-1}\bmod q_1\). The common
  tail drift is independent of both sampled exponents. After fixing
  the arithmetic parameters, the weight has integral \(L/2\) and
  log slope uniform on \([L,2L]\). Thus the two exponent averages
  can be taken separately in the order used. Positivity and
  preservation of constants of the strong limit give the factor
  assertion for \(\mathcal F\) by Jensen and polarization.
* The three-colour identity counts equal pairs minus one. The unused
  coordinate in each of the first two terms after multiplying by
  \(W^{(2)}\overline{W^{(3)}}\) is still in \(\mathcal H\).
  The final term yields a sum of nonnegative squared norms. This
  handles the upgrade from \(\mathcal F\) to \(\mathcal H\). The
  multiplier argument does not presume that products \(f_jW\) are
  structured.

### Relative mixing and preservation of the law

* In \(J_\tau(Y)\) a product of functions of **all** base coordinates is
  a single base function before passage to the limit, even after
  dividing all indices by one index. The first relative estimate
  controls a centred term against this test in \(L^1\), uniformly in
  that product of bounded tests. This justifies conditioning the pair
  on the entire base array. Relative independent products retain both
  estimates because after centring every tensor term has a centred
  factor at one coordinate and the other factor is bounded.
* Stationarity tests a bounded pretentious kernel on the relative
  square. Representatives in each cell can be genuine translates
  at a cost of at most twice the variance. A single bounded tensor
  approximation to the original kernel can therefore be translated
  to give all the representatives. The coefficient after contraction
  against \(T_rV\) is a function of the base. Stationarity in both
  orientations forces the kernel to depend only on the common base.
  The relative-square spectral argument then controls both estimates.
* For preservation, on \(Y\times_U Y\) the norm squared of
  \(\mathbb E_r T_r(f\otimes\bar f)\) is
  \(\mathbb E_{r,r'}\|\mathbb E(T_rf\,T_{r'}\bar f\mid U)\|_2^2\).
  The conditional law hypothesis converts the latter inner
  expectation to the one over \(B\) on \(X\). This is why a test
  varying with \(N\) in a module approximation is permitted.
  The argument repeats at each successor and passes through increasing
  joins. Separability gives a countable stabilization stage.
* In the weighted tower argument, the intertwining assertion follows
  from the spectral theorem applied to conditional expectation under
  an invariant joining. For the diffuse component the tensor-square
  norm bounds the supremum over **all** unit vectors, so conditioning
  the varying approximation vector on the independent pair produces
  an admissible test. Positions 2 and 3 require the version with
  \(x_1\) independent of \((V_2,x_3)\) or \((x_2,V_3)\).
  Once this has been proved, integrating \(b_1\) out of the
  equal-pair identity and squaring the remaining dot product over
  \(\mathcal F\) proves balance over \(B\).

### Saturation, the square, and the line list

* The edited [Part III transcript](../../../transcripts/rokhlin/part-03.md#t1580)
  and its introductory correction distinguish constructing saturation
  from using a square after saturation. Here all further admissible
  systems are tested by the energy increment construction. Finite-stage
  coordinate tests are dense on the inverse-limit joining because
  the projections preserve the stated laws and the finite set of
  coordinates generates. Monotonicity under pullback suffices even
  when the limiting data field strictly contains the join of old
  data fields. Thus the class allows another joining of an extension
  whenever its conditional law over the designated base is admissible.
* In particular \(Z=J_\sigma(Y)\) over \(V=\mathcal Q_\sigma\) is
  admissible under projection to \(a\). It remains so after adjoining
  \(y_b\) to \(V\) for a separated pair, because
  \(\operatorname{Law}(y_a\mid V,y_b)=\eta_{u_a}\). In
  \(J_\tau(Z)\), write \(E=\mathsf C(J_\tau(Z)\mid J_\tau(V))\).
  Columns are independent in separated pairs given \(E\) by relative
  mixing and preservation. The row law given \(E\) follows from
  saturation for \(\mathcal Q_\tau\), and the enlarged base allows
  conditioning on another entire row as well.
* With \(J\) a separated pair of columns, use saturation for
  \(\mathcal Q_\tau\vee\mathcal O_J\) under projection to row \(b\).
  At fixed \(E\), the conditional distribution of this row given
  the two columns depends only on their entries in the row. Reversing
  this conditional independence gives the product of the two column
  laws conditioned separately on those entries. For the target
  \((a,j)\), use the same data field under projection to \(a\)
  with \(y_b\) adjoined. Here \(J\) is the other two columns of
  the row triple. The larger field contains **all of row \(b\)**,
  including \((b,j)\), and **both full columns** omitting \(j\).
  The kernel depends only on \(p_a\) and the two row-\(a\) entries.
  This agrees with [Part IV at 43:01](../../../transcripts/rokhlin/part-04.md#t2581)
  and permits conditioning down to the indicated submatrix.
* For a single column, saturation with \(\mathcal O_{\{j\}}\) gives
  independence of the whole row and column conditional on their
  shared state. The law of that column parameter given the state
  depends only on the shared \(u\) by the singleton marginal
  assertion. This proves independence of the two incident parameters
  given \(u\). Nothing here asserts joint conditional independence
  of multiple incident parameters.
* In the lower square of the operator proof the five frozen variables
  are \(z,c,d,x,y\). Given them, \((a,e)\) and \((b,f)\) each have
  their column law given \(c,d\), respectively. They need not be
  independent of each other under this conditioning. The conditional
  expectation of a test of \(f\) given \((a,e)\) uses \(G(y)\)
  on \(e\), while that of a test of \(a\) given \((b,f)\)
  uses \(F(x)^*\) on \(b\). This yields \(FN=KG\).
  The same calculation for \(b,e\) yields \(F^*K=NG^*\).
  The Markov operators are contractions. The projections onto
  the essential range spans are a separate construction.
* Each edge intertwines the transverse active projections by the two
  identities and independent marginals. The projections on a common
  cell commute since one preserves the closed span of the other
  edge's ranges and is self-adjoint. Restricted to the intersections,
  both forward and adjoint essential range spans are full. The
  identities \(KK^*F=FNN^*\) and its three variants force all eight
  squares to be constant operators by product laws of any three of
  \(x,y,c,d\). Their kernels are zero by the range spans. This
  justifies the unitary polar parts without any assumption of a
  bounded inverse.
* Normalize the identity \(AD=CB\) using a reference point of each
  of the two conditional pair supports for one typical \(z_0\).
  The support argument uses continuity in the strong topology
  on unitaries, where multiplication and inversion are continuous.
  The common marginal laws \(\rho,\sigma\) satisfy
  \(\rho=C\rho D^{-1}\) throughout the product support of \(\sigma\)
  and conversely. Taking one element to be the identity gives a
  common translation-invariant support. The two supports commute
  elementwise from the reference conditional pair identity. Averaging
  a positive injective trace-class operator over the resulting
  invariant probability gives the required simultaneous eigenbasis.
  The spanning argument for \(D_z\) then only uses contractions of
  tests from \(D_x,D_y\), and the joint law \((h(z)U,U)\).
* At fixed \(u\), the weak average \(A=\mathbb EP\) of the random
  active projections has \(\operatorname{Ran} P\perp\ker A\) almost
  surely. This follows on a single conull set by separability.
  A vector in the range orthogonal to the first draw's exact lines
  is killed by almost every independent second draw since commutation
  puts its image in the common exact span. Thus \(\langle Av,v\rangle=0\)
  and \(v\in\ker A\), forcing \(v=0\). This proves exact spanning.
  For a pair of occurrences the common span is generated by a
  subset of either orthogonal list. Hence lines from independent
  draws are equal or orthogonal.
* The conditional line enumeration requires the absolute trilinear
  functional to be Borel on the product of fibre Hilbert spaces.
  The norm bound follows by pairing \(g(x_j)h(x_k)\) with \(f(x_i)\)
  and applying pair independence to the first factor. Finite
  coordinate approximations therefore suffice. The normalized
  phase-vector relation has countable sections by orthogonality and
  uniqueness of partners. Lusin–Novikov applies on a Borel conull
  parameter set. The mixture of the enumerated conditional
  distributions has a countable orthogonal support because equality
  or orthogonality is a closed relation in the Hilbert–Schmidt metric
  on rank-one projections. Its support graph is Borel by integration
  of open-ball indicators. Equivariance uses only positivity of atom
  masses, independent of the actual enumeration.
* This use of [the Rokhlin manuscript](https://github.com/openai/math/tree/main/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026)
  tracks its Proposition 3.5, the one-column part of Lemma 3.6,
  Proposition 4.8 and Lemma 5.1. Proposition 5.5 additionally produces
  a block with a single automorphism carrying the witness. The
  subsequent orbit-cancellation argument needs one generator, as
  discussed in [Part II at 51:38](../../../transcripts/rokhlin/part-02.md#t3098).
  No analogous dichotomy for the infinite-rank group \(D\) is invoked.
  The arithmetic cycle and the perfect-correlation theorem supply
  the contradiction in this problem.

### Closed events and the final contradiction

* For closed events, the property of two hits forcing three passes
  to intersections of any fixed finite list of translates by a union
  bound. The weighted comparison at inner sizes
  \(\lfloor N_l/(2Q+2)\rfloor\) keeps the substituted indices within
  \(N_l\), with a fixed cost before outer limits. The weighted
  identity gives constant projection for every such intersection
  on \(\mathcal F\). Multiplying by
  \(W(x_2)\overline{W(x_3)}\) for \(W\in\mathcal H\ominus\mathcal F\)
  gives the full constant projection on \(\mathcal H\). Triviality
  follows because the translates of the event generate the system.
* On the conditional fibres, \(d a_i=a_j a_k\) and \(0\le a_i\le d\)
  force either three zero coefficients or three of magnitude \(d\).
  Parseval gives \(1/d\) supporting lines including the constant.
  Each supporting phase is constant on the event in the fibre,
  so the support is closed under products and conjugation. The
  single enumeration guarantees the same support at a shared
  position. Its dual label is uniform by vanishing of the other
  means.
* In the finite-template obstruction the offsets are
  \((0,-1082,-2857,-2391)\) and the initial depth 5772 works.
  A positive-level label is determined by three strictly earlier
  ones through the common hypotenuse. Distinct \(Y_i(t)\) have
  distinct pairs of linear factors, including when one factor is
  shared. The indicators at positive levels are pairwise
  orthogonal after centring. A fixed finite list of initial labels
  cannot support arbitrarily many such functions.
* In the Haar coset minimum argument, projecting to the three
  images of the annihilator \(L\) leaves conditionally independent
  fibres because the product of the three kernels is contained in
  the underlying subgroup. Two positive-measure sets of ambiguous
  labels can occur together by pair independence. Their sums
  cover \(\mathbb F_3\). Hence at least two spectra lie in the
  projected dual groups, forcing the claimed minimum by generation.
  Equality of all finite orders gives bijective projection in each
  slot and deterministic completion. For infinite groups the
  original triangle and autocorrelation calculation also checks
  out. In stating the essential closure observation, use “a function
  with no continuous representative.” A single change on a null set
  can produce a discontinuity without a second essential closure.
  The infinite generated support excludes this issue here.
  The integer lift above strengthens the conclusion.
* On the weighted triple, at least two copies of the colour are
  measurable on their active factors by the same ambiguity
  argument. If a set of fibres of positive measure never had full
  activity at any slot, the first and second weighted slots would
  both belong to this set with positive probability, since their
  law is relatively independent over the invariant factor. This
  justifies generating a group from the nonzero coefficients at
  almost every single fibre. There is no need for the union of
  all lines over occurrences to be a group.
* On each other listed triple all label Fourier coefficients are
  zero or unimodular by exact matching. A point satisfying all
  countably many constant character relations translates the law
  to Haar measure on the annihilator. The minimum property makes
  the events \(\{n>l\}\) closed in the ordinary joining. The
  closed-event theorem consequently makes \(n\) invariant. Each
  finite value of positive probability can be tested on its own
  finite template. If all values are infinite the phase obtained
  above contradicts the asymptotic equality theorem and \(M(Y|U)\).
  Indeed \(F=G=-H\) yields \(6\ell(q^2)=0\). Additive generation
  by rational squares and divisibility kill the entire map.
* The lower triangular mean corollary needs a summable subsequence
  before ergodic decomposition. For the weighted limit use the
  shrunken inner sizes, and for each template use a fixed small
  fraction of the original subsequence. Bounded multiplicity
  transfers the monochromatic error for every listed substitution.
  The ordinary separated pair estimates are available on the
  whole sequence once the weighted balance argument is applied.
  Both remaining rigidity inputs are stated for a limit inferior,
  which is sufficient.
