# Audit of the individual-input test

30 December 2026, 10:17 UTC. The first version reviewed is the
746-line `individual-inputs.tex` with Git blob identifier
`efc57f22a7cc2b236146e9a2a14c44b6d7ba82fd`.
This note also verifies the missing-leg argument proposed for the
new Section 5. The external dependencies are those of the draft.
In particular this review assumes the earlier alignment, tower,
descent, escape and tail results as cited.

## Outcome and a clarification

I found no new gap in the operator formulas or the existence of a
common measurable set for all cosets in the leg test. The same set
works for both legs. In the projection argument the invariant domain
of a fixed normalized character $\alpha$ is the domain where its
support lies in $F$ and $\alpha_p\in p^{-a_p}\mathbb Z_p$. The
congruence $\alpha_p\equiv\epsilon_i r\lambda_p\bmod p^{-d_p}$
can be imposed by a multiplier from $W_0$. That congruence can
vary under time translation. The first version's line 310 on the
invariant domain should specify this distinction.

## Original coefficients and corrections

* Multiplication by $r\ne0$ bijects rationalized orbits in the active
  domain. On $D_r$ the corresponding individual normalized sums are
  orthonormal over the stationary base, including at the zero label.
  The maps from the original inputs are contractions in both norms.
  On a finite union of partial graphs with $k$ bounded, a bounded
  coefficient function can be realized by a bounded input, after
  multiplying by the inverse transfer phase and $k^{1/6}$. Truncation
  gives dense range on $L^2(D_r)$. The inverse norm can grow with
  the truncation. Only density is needed, since with one fixed bounded
  input the trilinear functional is bounded by its supremum norm
  times the two partner $L^2$ norms.
* Heights are measurable on $W$. Indeed their bounded exponentials
  are eigenfunction multipliers with eigenvalues supported at a
  single prime, so multiplication by a finite window in $W$ gives
  pretentious vectors. A countable family recovers the height.
  Invariant functions are measurable there by the same argument.
  Thus $D_r$, the invariant orbit size and the original depths are
  available on $W$. Adding Haar units tensors with a representation
  which has pretentious spectrum, so the new pretentious factor is
  precisely $W_0$. Ergodic components project to the original ergodic
  component by probability fibres after normalizing the measures.
  In particular a returning component stays returning when its
  compact variables are added and the original cocycle is retained.
* Rotation of the auxiliary units transports the local subgroup by
  multiplication by a unit. The subgroup is open, hence unchanged.
  Fixed rotations followed by Haar integration therefore make its
  threshold readable on $W$. After decreasing the depths the circle
  construction of [D], Section 11 still applies. The changed lift
  differs by an element of the enlarged arrival lattice. The single
  compact correction in the draft obeys the square law modulo the
  original arrival lattice. Its three initial characters cancel by
  $s^2+t^2=1$, leaving precisely the phase of the original residual
  formula. This also checks the sign of the transfer at the third
  state.
* With the invariant character domain interpreted as above, the
  Fourier mode projection is a twisted spectral projection. The
  negative optimized twist can be removed by the lower-system
  product rule and its inverse, and the remaining twist is pulled up
  from $Y_0$. The difference between admissible parameters annihilates
  the compact error and is in the open subgroup of good frequencies
  for the original lift. Changing the unit variables by a fixed
  rotation and multiplying the parameter by that rotation therefore
  leaves the prescription unchanged. For each fixed rotation a
  countable partition suffices. Averaging gives the claimed restriction
  to functions from $Y$. It follows that $P_c$ leaves $J_iL^2(D_r)$
  invariant, hence reduces it. Products of two coefficient vectors
  with opposite conjugation cancel the two compact characters exactly.
  The modulus conclusion extends from bounded vectors to all vectors
  of an individual range by $L^2$ approximation.

## Reference and weak limits

* The normalized coset representations, lower system, and all local
  translation systems constitute a countable list of pretentious
  representations. On a component lacking a height, use the auxiliary
  one of [D], Section 9. The product with the independent added
  circles preserves pretentiousness of the lower twists by the
  Fourier expansion in those circles. The local fibre action has
  pretentious spectrum by direct integral over additive frequencies.
  Strong convergence of its operators and inverses gives convergence
  of the fibre translations in local measure. The normalized
  displacement then descends from the auxiliary variable by testing
  on a finite window of mass one there.
* For two samples the reference-state change $z=T_qw$, $q=s^0$,
  cancels the common displacement since both sums of squares equal
  one. To compare tails only the four leg states have to be localized.
  In particular no assumption of tightness of the initial states
  $T_{1/q}z$ is needed. On a finite $z$ window the ratios to the
  reference converge strongly in the coupling, which permits the
  simultaneous localization. For each pair the weighted tail bound
  gives valuation at least $-2\max(v_p(d),v_p(e))$ after division
  by the square of the first leg. The lower bound is symmetric.
  The change of lift contributes an integral arrival error in all
  sufficiently large coordinates outside a set of small mass. Minimum
  valuation legs in the two samples then give equal residues for the
  two displacements. These estimates give convergence in local measure
  in the restricted product topology.
* The reference is selected from a law on countably many separable
  spaces of operator families and measurable displacement functions.
  Convergence in probability on the product coupling gives convergence
  in probability of these random data over the second copy. Any
  typical limiting datum in the support is approachable by actual
  samples at all sufficiently large scales. The reference is therefore
  independent of the inputs. One may include the second slope itself
  among these data if desired.
* The weak limit of the weighted translations preserves each coset,
  as does its adjoint. Both keep the supremum bound on bounded inputs
  by weak closedness of the ball with that bound in $L^2$. Products
  of the two normalized translates converge strongly in the joint
  sample and state $L^2$ space for bounded inputs. The phase difference
  converges in local measure and is bounded. After these replacements
  the weak limit is tested on fixed vectors at every slope, so bounded
  convergence suffices. Distinct coset pairs differ by a nonpretentious
  character in a leg, giving scalar orthogonality by [D] and the
  four-linear-form estimate. Approximation by finite coset sums uses
  a fixed bounded slot at each step, as required to avoid assuming
  a uniform supremum bound for arbitrary partial sums.
* For a globally diffuse profile two independent component draws
  almost surely have no common positive coset of its spectral measure.
  The comparison and its reference choice can be performed for this
  fixed pair with combined spectral data. A nonzero term in the
  cross average would require the same coset at every position.
  Integrable domination on component pairs gives zero globally.
  This is why the global sum of coset spaces suffices despite its
  possible difference from the direct integral of the component sums.

## The common set in the original version

The Riesz vector formula with inner product linear in the test
has the displayed conjugations. All the vectors are bounded by
the projection, adjoint and multiplication bounds. The countable
operators, cosets and partner tests suffice because each fixed
coefficient is continuous in the weak operator variable, and
one can approximate the two partners in $L^2$ with the fixed input
bounded. The normalization of the ratio operator on a single coset
gives a tight family in $L^2$, allowing a finite approximation
of a leg multiplier after transferring it to the other leg. This
is uniform in the samplewise choice from the finite family by
summing the squared errors. The null space therefore reduces all
bounded multipliers in the global coset factor of $Y$. Quotients
$f\bar v/|v|^2$ on $|v|\ge1/n$ lie in that algebra, so every
coset is recovered on the support of any Riesz vector. In this
version one can also identify the two leg null spaces directly.
The injection $(m,n)\mapsto(m+n,m-n)$ sends the triangle at
scale $N$ into the triangle at $2N$ and interchanges the legs.
The nonnegative squared integrals then compare in both directions
with bounded loss.

## New Section 5, including transfer to the original partner

I also checked the 237-line `exploration/lead-dec30/ang-pair.tex`
as of 10:18 UTC. The following verifies the additional steps.

1. Let $d_i,d_j$ be the two legs and $q=s^0$. At finite samples
   the candidate missing vector is, up to a scalar of modulus one,
   \[
      T_{1/d_j}\big[
         \mathrm e_{-r}(\mathcal V'_s+\mathcal V'_t)
                  \overline{G_{3,e}}\,
                  \overline{T_{d_i}G_{i,c}}\big].
   \]
   In the variable before $T_{1/d_j}$, the two support conditions
   give $r,d_i^2 r\in I_y$. Subtraction gives $d_j^2r\in I_y$.
   Thus the missing character is admissible. The phase exponent
   inside the bracket is
   \[
      b-b_i-\mathcal V'_s-\mathcal V'_t
        =b_j-(\mathcal V_s+\mathcal V_t+R_s+R_t)
   \]
   modulo the groups annihilated by $r$. The rightmost term in
   parentheses is on $Y$ itself, so the whole vector lies in the
   required $J_j$ image even in the presence of the two compact
   corrections. The scalar from the coset normalizations does not
   affect membership. Strong convergence of the two relative
   shifts and of the bounded multiplication operators leaves
   just the adjoint reference vector converging weakly. The
   closed image is weakly closed, proving the asserted membership
   for almost every limiting slope.
2. The preimage of this vector lies in the single prescribed coset
   range by the intertwining. Pairing against a countable dense
   list of realizable bounded partners therefore tests vanishing
   on a common full-measure slope set. Scaling a realized partner
   to the unit ball cannot change nonvanishing. The argument
   produces one fixed original partner whenever the squared
   overlap is nonzero.
3. On the set where $r$ annihilates the larger lattice, a bounded
   positive $L^2$ test from $W$ is unchanged by $J_i$. For a
   typical reference slope and almost every lower state the shifted
   height inequalities have positive probability individually,
   because either leg can acquire arbitrarily large positive
   valuation even at $2$. They are independent across primes.
   Almost surely only finitely many fail by measure preservation
   and admissibility at the shifted state. The second
   Borel–Cantelli lemma makes the sum of failure probabilities
   finite, so the probability of simultaneous success is positive.
   This justifies the covering used in the third-input criterion.
4. Applying the missing-leg identity to the after-correction
   trivial character test gives measurability on $W$ of the
   product of $|M^*\overline{G_{3,e}}|$ with the positive shifted
   test. Integrating over the slopes and using the covering gives
   measurability of the modulus itself. This step matters because
   weak convergence alone does not justify passing moduli. The
   conditional squares are the sums of the squared moduli by coset
   orthogonality against bounded pretentious functions and $L^2$
   approximation. A supremum bound of one on the original profile
   yields the same bound on each conditional square.
5. Cauchy–Schwarz with the missing partner, whose projected $L^2$
   norm is at most one, bounds each scalar squared kernel by the
   corresponding squared overlap. Summing over the two specified
   cosets gives the claimed inequality without a multiplicity loss.
   Zero is detected exactly by the missing-leg argument. The
   covering also proves the third criterion by approximating the
   trivial test and projecting it to coset one.
6. A countable weakly dense list of cluster operators and a countable
   norm-dense list of third profiles suffice to define the support
   $A$, since the subspace of vectors vanishing outside it is weakly
   closed. The positivity of the angular averaging kernel then gives
   the support test for either leg. The substitution
   $\theta\mapsto(1-\theta)/(1+\theta)$ preserves the product measure
   class, with only the prime two and infinity requiring equivalence
   in place of equality. The two normalized spectral products have
   the same centring, so this interchanges their actions on $W$.
   This establishes equality of the two sets themselves.
7. For the signed projection, the Riesz tests use a fixed pair of
   bounded partners. Continuity of the signed integral in its third
   variable and approximation of the two opposite slots with a
   supremum bound on the fixed input supply the required dense
   extension. Projecting an input to the signed span preserves the
   integral, and the trilinear estimate gives the stated bound.
