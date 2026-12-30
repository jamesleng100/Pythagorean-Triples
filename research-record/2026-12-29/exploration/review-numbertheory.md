# Referee audit of the arithmetic and module arguments

I checked §§14–24 of the draft of 29 December 2026. The linked sources
below are the versions I used to check the statements of the external
theorems. This review checks deductions from those inputs. It does not
verify their proofs independently.

## Findings and dependencies

I did not find a fatal gap in the arithmetic inputs to the later
transport arguments in this pass. I flagged two assumptions that
should be explicit. The maps \(U_N\) in the finite-profile lemma
of §21 and \(\lambda\) in the place lemma of §22 must be
homomorphisms. The §21 lemma uses the full polygon law. The optional
congruence restriction of the moving-prime lemma in §18 applies
later, when conditioning on a truncated profile. These assumptions
hold at the applications.

I also flagged an ambiguity in the scope of the optional root
assertion in §24. The revised wording now states the proven
version in which **both** character values are replaced by independently
chosen roots of **the same** bounded order \(b\). When constructing the
three points of the graph group in that section, multiplication by the
common root \(v\) uses \(v^b=\theta(u)\) in each slot. Replacing just one
value and keeping the other one unrooted would require a different
argument. The application to reassembly with exponent \(\ell^a\)
uses the simultaneous version with \(b=|H^0|\).
All single-character estimates there then follow by
raising to \(b\).

The key later applications are the following.

| Input | Where it matters | Essential quantifier |
| --- | --- | --- |
| §15, cubes for \(n^2u(n)\) | §16 and the additive tests with finite defects | The homomorphism may vary with the averaging interval. |
| §16, first differing coordinate | Lifting a square relation through a local quotient, including §32 | There is no bound on the length of the filtration. |
| §17, scalar classification | §19 and the archimedean test in §31 | The homomorphism is fixed. The real and complex drifts may vary with \(N\). |
| §18, orbit argument | §§28–36 whenever a fixed ratio has an atom | In an arbitrary abelian orbit group the resulting finite subgroup can be nontrivial. |
| §18, sparse local lift | §§19 and 32 | The residue has characteristic zero and admits a single exponent off a summable exceptional set. |
| §21, primary lift | §§22 and 36 | The exponent bound \(\ell^a\) is fixed for a given module. No nilpotence bound on the ambient ring is necessary. |
| §22, places | Reduction to \(\overline{\mathbb F}_\ell^\times\) in §36 | Part 3 uses an implication over the algebraic closure. It does not itself prove the missing implication. |

The main argument can in fact bypass the reassembly results of
§§19–20 and §§22–25. In §29 a fixed action with no nonzero sparse
vectors has no fixed-value events at either ratio by the two-term
orbit estimate and fixed-grid comparison. Apply the theorem of
§32 to \(g(q)=q\). The only use of §29 inside the proof in §32
is the elementary calculation that
\[
 r_1^2(x-y)+y+z=0
\]
for fixed rational vectors permits at most one slope unless
\(x=y=-z\). That calculation is independent of the conclusion of
§29. The same reasoning applies to the induced module in §30.
For positive characteristic one can take the scalar hypothesis
over all fields directly in §36, as described below. This leaves
§§15–18 and §21 as the material arithmetic inputs from this part
of the paper. The standard extension theorem for valuations is
still used to separate the free defect generators.

## External analytic inputs

* [Manners, Theorem 1.3.3 and Definition 1.3.2](https://arxiv.org/pdf/1811.00718#page=5)
  give **exact** agreement on a dense subset of the partial domain of an
  approximate polynomial on a sufficiently large prime cyclic group.
  Here the group dimension is one and the polynomial degree is the
  cube dimension minus one. Bounded complexity is sufficient for the
  finite list of coordinate models by Definition C.5. Definition C.10
  includes continuity, C.11 gives the difference criterion, C.17 lifts
  the polynomial map on \(\mathbb Z\), and C.19 controls the bounded
  lift's coordinates. An arbitrary change of lattice representative at
  each input is permitted. The step that fixes the final lattice
  multiplier on a dense subset is needed for precisely this reason.
* [Frantzikinakis and Host, Theorem 5.6](https://arxiv.org/pdf/1403.0945#page=29)
  permits an arbitrary positive error function of the complexity
  parameter. All three factors are polynomial sequences. The rational
  subgroup is from a finite family at fixed complexity. These facts
  justify the subsequence argument giving bounded complexity and
  asymptotically total equidistribution. Theorem 6.1 in the same paper
  is uniform over bounded multiplicative functions and permits an
  arithmetic progression restriction with normalization \(1/N\).
  It therefore applies to the varying normalized multiplicative
  phases used in §15.
* [Frantzikinakis and Host, Theorem 1.1](https://arxiv.org/pdf/1403.0945#page=2)
  controls the uniform remainder in the cyclic \(U^s(\mathbb Z/N)\)
  norm itself. Theorem 8.1 applies for an ambient prime between \(N\)
  and a fixed multiple of \(N\), including the choice of length
  \(p-1\) with ambient prime \(p\). Its structured part is convolution
  with a fixed probability kernel and its spectrum has bounded size
  within \(O(1/p)\) of rationals of bounded denominator. This supports
  both the moving-prime comparison and the finite-character estimate
  used to combine local unit groups.
* [Balog, Granville and Soundararajan, Theorem 2.1](https://dms.umontreal.ca/~andrew/PDF/MultAPs.pdf#page=8)
  states the Halász bound with an arbitrary \(T\ge1\) and error
  \(O(T^{-1/2})\). For a fixed atom lower bound, taking \(T\) large
  but fixed suffices. No estimate uniform in an unbounded
  archimedean frequency is needed.
* [Frantzikinakis, Klurman and Moreira, Theorem 3.1](https://arxiv.org/pdf/2407.08360#page=12)
  is used for the scalar ratio cancellation. It permits a distinguished
  aperiodic test on a linear form independent of the other forms,
  an irreducible binary quadratic, even extensions and the shifted
  grid in a homogeneous convex sector. Any nontrivial Fourier mode
  of the two angular ratios in §17 has such a split factor if no
  positive power of the phase is pretentious.

## Deductions checked in the draft

### §14. Scalar fields and prescribed marginals

* The subset-sum argument for a characteristic-zero field uses a
  complex embedding of a countable field. Dividing by a largest
  scalar gives bounded ratios whose nonzero limits are one, by
  applying the argument and real-power characters. For a finitely
  generated field in positive characteristic the indicated valuation
  can be built on a rational function field over a finite extension,
  then restricted and extended algebraically. The finite list of
  coefficients, all relevant nonzero subsums, and their inverses are
  integral. The fundamental inequality bounds both the residue degree
  and the index of value groups. A finite-index extension of a
  finitely generated free abelian ordered group is again finitely
  generated free abelian. This permits a multiplicative section.
* The induction for the law \((x,x+Sy,y)\) uses a copy of the
  previous assignment for every nonempty variable set \(J\).
  Its edges retain the law because sums of independent Haar samples
  on a subgroup are Haar there. On a word-line the initial value
  is independent of the sum over \(J\), including at vertices with a
  repeated symbol. The Cartesian product construction uses colour
  patterns on one entire finite vertex set. Thus every edge retains
  the required marginals in each stated law.
* For the reduction to a finitely generated subfield off a summable
  exception, stop when the exceptional harmonic sum reaches
  \(\epsilon\). Distinct forms give the \(O(1/(pq))\) bound by
  injectivity on their two values even if \(p=q\). For one form,
  distinct primes reduce to divisibility by \(pq\) and a repeated
  prime to \(p^2\). Discard the zero lines first. The first moment
  of exceptional divisors of \(m\) is \(\epsilon+o(1)\), and the
  simultaneous and square-divisor costs are
  \(O(\epsilon^2)+o(1)\). This gives a positive fraction with exactly
  one escaped linear factor. The same hypotenuse up to a fixed
  factor of 25 then prevents the two simultaneous equations.
* In the final grid, \(\theta_1\) can extend both \(\theta_0\) and
  reduction since they agree on their common unit group. The
  finite generation of the new value group makes its image finite
  in the torsion target. Exceptional conductor primes are included
  to exponents divisible by the order of that finite image. Other
  exceptional primes below the cutoff are avoided. This explains
  why the character test made before the field extension still
  gives the correct angular labels afterwards.

### §§15–16. Additive perturbations and arbitrary length

* Integral cubes in \([N]\) have all increments in \((-N,N)\),
  so a prime cyclic group of size above \(2N\) retains their distinct
  parameters. The lattice ambiguity in the Manners lift is finite
  after the smooth factor is bounded, the rational factor fixed in
  its finite set of cosets, and the equidistributed factor reduced
  to its fundamental box. Commensurability is applied to the rational
  element on the right of the subgroup lattice. The final real
  polynomial need have no bounded coefficients.
* Subtracting the constant Laurent coefficient and dividing by the
  largest remaining coefficient produces a subsequential nonconstant
  limit on \(t\in[\delta,1]\), even for unbounded original
  coefficients. The nil-coordinate box is Haar-uniform, and the
  discorrelation theorem against every power of the normalized
  phase gives its independence from the pair consisting of the
  rescaled integer and that phase. The graph of a genuinely
  box-dependent Laurent polynomial modulo one has measure zero
  under this product law by the real polynomial zero-set bound.
  If the limiting expression depends only on \(t\), the fixed prime
  overlap supplies the real identity for \(R(pt)-R(qt)\), before
  exponentiation. The two distinct primes rule out each nonzero
  exponent separately.
* In the Gaussian overlap step the chosen Gaussian primes generate
  coprime ideals, so the count has variance \(O(S)\) for fixed
  harmonic sum \(S\) as the triangle grows. The preimages are
  contained in \([-N,N]^2\) for odd split prime norms. Choosing
  \(S\) sufficiently large leaves two distinct fixed rotations
  with dense overlap. Their directions cannot differ by a multiple
  of \(\pi/4\). Indeed \(|\alpha|^2/|\beta|^2\) is the ratio of two
  distinct odd primes, which has neither the form \(r^2\) nor
  \(2r^2\) for \(r\in\mathbb Q\). All eight linear forms are
  therefore pairwise independent.
* Repeated differencing along the kernels of the other seven forms
  really can be performed inside an arbitrary dense set of retained
  points. The intersection count is applied afresh to the common
  intersection of earlier translates. At the end, fixing \(x\)
  and the shifts leaves a polynomial of degree at most two in
  \(y\) with the desired leading coefficient. The \(O(N)\) bound
  on the number of \(y\)'s forces enough parameter choices with
  at least three such \(y\)'s. Popularity of the retained projection
  gives a dense restriction on which \(u(L_i)\) is fixed at that
  \(N\), and this can be repeated through all eight slots.
* For the rare-value test, approximating the weight by boundedly
  many torus modes allows the frequency to be absorbed into two
  tests other than the one controlled by the generalized von
  Neumann inequality. The structured approximants have common
  interval and congruence cells. The integral in the designated
  slot is bounded by the square root of the number of coincident
  rare labels divided by the square of the normalization. In
  particular each designated integer has \(O(N)\) preimages and
  each rare value at most \(2\epsilon N\) preimage integers.
  This gives \(O_\eta(\sqrt\epsilon)\) after the cell split.
* In the first-difference proof a rank beyond \(K\) has frequency
  at most \(1/K\). On \(V_N>t\) the prefix ratios are prescribed
  for either rotation. The rank tail conclusion passes to the
  compactified rank lists by the open-set bound. The two-list law
  is dominated by a fixed multiple of the product law through
  injectivity of the corresponding pair of linear forms. Thus two
  of the suprema can agree only at atoms up to null sets, whereas
  \(V\) has no atoms. The seven selected finite rank lists specify
  three whole legs. At the first disagreement of the two rotations
  any three adjusted legs cannot all agree. This identifies the
  first differing index on a set of positive mass and contradicts
  the vanishing maximum atom.
* For the local lift, the finitely generated subalgebra before
  localization includes the images of all primes required in the
  box and their inverses. The denominators inverted lie outside
  the original maximal ideal. The Krull intersection theorem
  therefore permits simultaneous preservation of all the finitely
  many tested inequalities. The additive logarithm on principal
  units extends by divisibility, and only differences between
  units of the same residue are used to select the first nonzero
  coordinate. The discarded higher powers are in \(I^{J+1}\).

### §§17–18. Characteristic-zero residues and sparse lifts

* The Gaussian test of the real logarithm gives positive Lebesgue
  measure for the subgroup of pretentious real frequencies. This
  subgroup is Borel and must equal \(\mathbb R\). Its primitive
  character component is trivial by connectedness and the
  archimedean exponent is linear. The summable truncated second
  moment follows by integrating over the interval supplied by the
  difference set of a positive-measure bounded sublevel set.
* In the Euler model the drift \((2-\rho_3(p))v(p)/p\) is common
  to the two ratios. Small-prime valuation errors of order at
  least two and large exceptional \(v(p)\)'s can be discarded by
  probability. The remaining independent series converges by
  square summability. The fixed-grid cancellation of a nontrivial
  angular Fourier coefficient applies after truncation of the
  local variables and slope. If no angular power is pretentious,
  the joint limit has two independent Haar phases, and the
  normalized scalar equation gives a null closed event. The
  cases of infinite positive or negative drift are covered by
  dividing by that drift's exponential exactly when needed.
* After taking a power of the angular phase, infinitely much
  reciprocal mass of nonzero complex increments would produce
  infinitely many independent fair bits altering only one leg.
  Conditioning on the other data, every finite block gives a
  Sperner bound on each point mass, uniformly in all other bits.
  This rules out conditional atoms. Given the other leg's
  limiting additive value and slope, the finite-root choices and
  the exponential leave only countably many possibilities for
  the selected nonzero leg term on the equation. Finally, after
  sparse truncation, the derivative of the scalar identity
  forces exponent two or the constant case.
* In the orbit argument, positive upper density of a single
  ratio in \(D/\operatorname{Stab}(v)\) gives positive Haar
  measure to the subgroup of pretentious characters on this
  quotient. The exponent and primitive character maps are Borel
  homomorphisms by the compact sublevel criterion. The open
  subgroup is compact and the two images are respectively zero
  and finite. Integrating normalized prime sums over the open
  kernel shows that all but a summable exception of prime
  images lie in its finite annihilator. This argument also works
  for one integer variable by the squared mean and Halász's
  criterion.
* For a varying homomorphism, the overlap of the large-mean
  character set with its translates has integral the square of
  its measure. The set of positive overlaps is open and has
  measure at least the original measure. A shortest word in its
  generated subgroup has uniformly bounded length because the
  translates at every third step are disjoint. This covers the
  disconnected dual used in §21 as well. For the bounded
  exponents in the Halász estimates, prime number theorem partial
  summation gives
  \(\sum_{p\le N}(1-\cos(t\log p))/p
  =\log(1+|t|\log N)+O(1)\).
  Approximate additivity and integration on the compact subgroup
  then remove the twist at bounded cost.
* For a phase supported on moving primes, the convolution
  \(f=1*h\) has bounded \(\sum |h(d)|/d\). The tail with many
  distinct primes is uniformly small after exponential weighting
  in that number, and the nonsquarefree mass tends to zero.
  With a bounded number of factors and \(d\asymp N\), a largest
  prime lies above a fixed positive power of \(N\) in an interval
  of bounded endpoint ratio once the other factors are fixed.
  Its reciprocal sum tends uniformly to zero. Thus the sum of
  \(|h(d)|\) up to any fixed multiple of \(N\) is \(o(N)\).
  This justifies the progression estimates at varying frequencies
  after partial summation near bounded-denominator rationals.
* Fourier closeness alone does not compare an unrestricted
  nonlinear relation. The prefix argument uses both uniqueness of
  a missing prefix and the affine equation on the next layer.
  At the first interval with a light slot, two simultaneous first
  light times within a small interval have total cost
  \(O_d(\epsilon)\) by independence in the model and comparison
  of cosets. At isolated large steps the next-layer condition is
  a coset within the fixed heavy parent cosets. On all other
  intervals the one newly light prefix is forced by the others
  at the end of the interval. For fixed other full values these
  possible forced prefixes are nested by uniqueness. They can
  first be light in at most one of the intervals. This is the
  required bound independent of the filtration length.
* For an exponential relation the label is \(bw\), and the
  difference of exponentials equals the difference of their
  arguments times a unit with residue one. A changed label in
  \(I^{k-1}M\) contributes exactly its additive increment times
  the fixed coefficient modulo \(I^k M\). Hence the filtration
  used in the proof has the three requisite properties. The
  subring reduction preserves all tested nonzero labels. Taking
  logarithms at the nonexceptional primes leaves at most \(e\)
  possible roots of unity in the local ring by simple-root
  uniqueness.
* At any level with initially bounded active reciprocal sum,
  extract a fixed summable set and a moving set by diagonal
  stabilization. The former is represented by the joint local
  valuations, the latter by independent integer samples in each
  slot after the prescribed finite truncations. The positive
  model probability and determination of a single missing
  label give the moving bound by the uniform atom test. For the
  fixed primes prescribe the fair bit changing just one label.
  The rational-vector antichain bound then gives a uniform
  bound on that reciprocal mass as well. The heavy-prefix
  conclusion fixes the previous level on a positive fraction of
  solutions. At a proposed jump to unbounded mass the equation
  on the next layer therefore reduces to an additive relation
  with fixed right side. The rare-value estimate forces an atom,
  contradicting the uniform atom bound. This closes the threshold
  argument even if each \(N\) uses a different local quotient.

### §§19–20. Local separation and bounded exponents

* The Bohr ultrafilter requires simultaneously avoiding every
  prescribed summable set of divisors of \(P_2P_3\) on a set of
  positive upper density. A finite intersection only involves
  the union of finitely many such sets. For the finitely many
  pretentious phases used in a fixed approximation one first
  chooses the slope interval, then two distant cutoffs with
  almost identical partial drift vectors, and then the common
  exponent of the small primes. The outer cutoff and the grid
  can remain fixed while the inner interval length tends to
  infinity through the later cutoffs' tenth powers. This gives
  positive upper density in ordinary triangles up to a fixed
  enlargement. No simultaneous avoidance of the same primes at
  \(P_1\) is needed.
* At a localization with finite-value residue, §18 puts the
  nonexceptional primes in the \(e\)th roots on the cyclic
  module of each nonzero vector. There are at most \(e\) roots
  by reduction. The second ratio fixes its vector by prime
  avoidance and the finite Bohr constraints. The relation then
  forces the first ratio to have one value on its own discrete
  orbit group. The Bohr constraints force that value to be the
  identity. At any remaining localization, reduce the module
  generated by the three vectors. A nonzero quotient modulo the
  maximal ideal exists by Nakayama. Any nonzero linear functional
  on this quotient gives three nonzero scalar coefficients by
  §17, forcing dimension one. The unit coefficients of the
  resulting cyclic module allow §16 to lift the residue equality.
  Again the Bohr constraints identify the two constants exactly.
* Joint injectivity uses every maximal ideal, or a countable
  subfamily separating the countable group. It does not require
  the product group of all localizations to be countable. The
  image of the given module is countable. Dualizing the injection
  gives the asserted surjection. A law supported on a smaller
  subgroup suffices for positivity because its marginals are Haar,
  making each colour integral continuous under translation of
  the law. Averaging its translates gives Haar on the desired
  subgroup.
* In the bounded-exponent cube argument, a positive density of
  good cubes gives \(\gg N\) good differences each realized
  \(\gg N\) times in the graph. The resulting energy is
  \(\gg N^3\). After the Balog–Szemerédi–Gowers and
  Plünnecke–Ruzsa steps, the subgroup exponent kills the vertical
  component of \(eb\) but leaves all the horizontal coordinates
  distinct. Thus each distinct vertical value of \(B\) contributes
  another disjoint translate of that dilate. Differencing a sum
  of functions of individual linear forms has the required
  projection count. This argument does not directly apply to a
  product of two linear arguments in one slot.

### §21. Primary torsion

* After identifying the bounded groups \(F_N\) on a subsequence
  there are finitely many character tests. Choose a subsequence
  on which each restriction has a fixed Dirichlet-character
  approximation off bounded reciprocal mass, or fails to acquire
  such an approximation on **any** further subsequence. Two
  approximants agree away from their conductor primes by the
  prime number theorem in progressions. A common modulus then
  gives the homomorphism into \(F_N/H_N^0\). If an unstructured
  restriction gave a large sum on a residue class and interval,
  divide out the gcd with the modulus and use the character
  expansion on the reduced class. Halász gives a bounded twist.
  Raising to a common multiple of the two fixed orders and using
  the prime estimate forces \(t_N=O(1/\log N)\). Undoing that
  twist at bounded cost gives precisely the excluded structure.
* The local profile includes unit residues at the conductor
  primes after division by the **entire** valuation there.
  Prescribing bounded valuations makes these conditions finite
  congruences. The tail of the fixed summable discrepancy set
  can be removed before applying the prefix comparison by
  multiplying by arbitrary inverse lifts of those discrepancies.
  This changes the labels only on the small tail event. It does
  not upset the unstructured-character argument, which allows
  changes on bounded reciprocal mass. On each retained congruence
  class the moving part has the product Fourier comparison.
  Independent uniform lifts explain all modes nontrivial on the
  lifting subgroup. This proves comparison for the prefix events
  on the designated quotients. If the probability is bounded
  below, the bounded number of heavy values per slot on each of
  the finitely many retained profiles permits fixing all quotient
  labels at a cost depending on this first bound.
* Write \(H_i\) for the group acting faithfully on each vector.
  The independent noise in that slot must have an atom of mass
  at least \(\delta\), by determination given the other slots
  and the profile. A uniform lift therefore forces the image of
  \(H^0\) in each \(H_i\) to have order at most \(1/\delta\).
  Injectivity into the product bounds the whole lifting group.
* Suppose an individual cyclic unit image has order
  \(\ell^m\to\infty\). For \(p\ne\ell\), take \(p\to\infty\),
  because the image factors through \(\mathbb F_p^\times\).
  A ratio of two distinct pairs of forms is a nonconstant
  rational function of degree at most two modulo all sufficiently
  large \(p\). Thus its exponent coordinate modulo \(\ell^b\)
  has maximum mass \(O(\ell^{-b})\). For \(p=\ell\) the
  corresponding nonconstant rational function over \(\mathbb Q_p\)
  has no atoms. Discarding its countably many possible valuations
  and finite torsion factors leaves an atomless procyclic
  coordinate. Compactness gives a vanishing maximum mass modulo
  \(\ell^b\) as \(b\) increases. Restriction to the equation
  event costs only the reciprocal of its fixed measure lower bound.
* Four independent samples on that event yield distinct permutation
  sums modulo \(\ell^b\) for sufficiently large fixed \(b\), by
  the union bound over pairs of permutations. The determinant
  is nonzero modulo \((\ell,X^{\ell^b}-1)\) even at \(\ell=2\),
  since all exponents remain distinct. The adjugate applies over
  the commutative ring to the four equations with values in the
  module. The first nonzero coefficient modulo \(\ell\) about
  \(X=1\) is a unit upon evaluation at \(g\) since \(g\) is a
  principal unit. Thus \((g-1)^l\) sends the generated module
  into \(\ell\) times itself, and \((g-1)^{al}\) kills it.
  A bounded binomial expansion contradicts unbounded order.
  With vanishing vector pairs the same argument uses only the
  remaining pairs, with at most four rows.
* To combine bounded local unit images, the common kernel of
  \(\bar H\to\prod_i H_i/\operatorname{im}_i H^0\) has bounded
  size by the bound on \(H^0\) and faithfulness. Unbounded
  combined image would persist in one effective quotient after
  deleting bounded primes. A bounded selection of primes tending
  to infinity then generates an image of size \(>4/\delta\).
  Character expansion at each such prime gives asymptotic
  independence of the eight slots. Here one can alternatively
  apply the bounded-order Weil estimate to the product of the
  distinct linear factors on a projective chart. A nontrivial
  mode has a zero of multiplicity nonzero modulo the character
  order at some selected form. Choosing the chart to keep that
  zero finite avoids any ambiguity from the point at infinity.
  Conditioning on all other factors now contradicts determination
  of the remaining label in the effective quotient.
* After bounding all unit images, fixing their lifts by a union
  bound and dropping the resulting restrictions leaves a
  valuation equation of positive probability with fixed unit
  coefficients. For any slot, splitting off the fair bits at
  large primes and integrating characters gives the bound with
  \(\exp(-c\sum |1-\xi(h_p)|^2/p)\). This yields a positive
  measure set of bounded energies and hence a subgroup of bounded
  order containing the prime images outside bounded reciprocal
  mass. Requiring no large exceptional prime in that slot costs
  a bounded factor by the independent local model. The finitely
  many small valuations can be prescribed. Thus the valuation
  label has a uniform atom. Its product with the unit label
  still has one because there are only boundedly many possible
  unit labels, even under arbitrary dependence. The independent
  noise restores the actual model with another bounded loss.
* At every truncation use the local subring generated by the
  finitely many required units and their inverses, over the
  prime ring. The finitely generated module over its localization
  is separated by the powers of the maximal ideal. Choose one
  power preserving all the required distinct orbit values.
  Simple-root lifting for the prime-to-\(\ell\) exponent gives
  principal units generating a finite abelian \(\ell\)-group.
  At the next level, on the subgroup fixing the old prefix,
  \(g\mapsto(g-1)w_i\) becomes additive modulo the next power
  and has kernel exactly the new stabilizer. To apply the
  rare-value test, extend each additive character to the whole
  finite orbit group, multiply by the prescribed coset indicator
  expanded in annihilator characters, and integrate. Two labels
  in different prefix cosets are separated by the annihilator,
  and two distinct labels in the same coset by the injective
  new increment. Hence the squared cell sums count only equal
  labels. This excludes a jump from positive maximum atom to
  vanishing one. Together with the uniform improvement at levels
  with positive atoms, the first crossing of the threshold
  \(c_*/2\) is impossible. The conclusion transfers back because
  the chosen local truncation retained distinct actual orbit
  values.

### §22. Reassembly, mixed characteristic, and places

* For a **fixed** finite-outside-summable homomorphism, the
  exceptional prime parts of \(P_i\) are tight on a discrete
  countable space. Truncate to finitely many primes of bounded
  valuation. Character tests factoring through the structured
  quotient then have the local CRT model, and all other modes
  vanish by scalar cancellation. Tightness upgrades convergence
  to total variation. The order of the lifting group is bounded
  by \(\delta^{-2}\), since one ratio determines the missing
  effective label given the other. The two-slot versions of
  the combined-image argument and valuation argument require
  no bound on the prescribed finite set of omitted unit images.
* For rational components, the primed vectors are zero on the
  square localizations and unchanged on the others. Hence both
  tuples satisfy the original equation at every solution by joint
  injectivity. The finite-product probabilities have the same
  lower bound. To rule out unbounded unit images, the finite
  group acts diagonally on the complexification of the span of
  the orbits. Faithfulness and the two-generator bound for a
  local unit group give an occurring character of unbounded
  order on some image. Its power \(|H^0|\) descends. On fixing
  the other data the equation reduces to a line in two unit
  phases, with either at most two solutions or one fixed phase
  ratio. For fixed \(p\) the procyclic anti-concentration above
  applies. For \(p\to\infty\), omit the bounded number of critical
  classes of the rational ratio and use the unique lifts along
  each inverse branch. Each character class then has mass
  \(O(1/d+1/p)\). This contradiction is uniform in the number
  of localizations. Stabilizing exceptional membership prime by
  prime in increasing finite products is adequate because a
  finite set of distinct words is separated in a finite stage.
* For the mixed lift the vectors \((\lambda(q)-1)v_i\), \(q\in D_0\),
  are \(\ell\)-primary torsion even when their exponents are
  unbounded over \(q\). Each finite packed list has a common
  exponent, so §21 applies at that stage. A unit of finite order
  prime to \(\ell\) reduces injectively on that part. In
  particular the prime-to-\(\ell\) image is uniformly bounded.
  At \(p\ne\ell\), an unbounded cyclic \(\ell\)-part would
  require \(p\to\infty\). The filtration by
  \((\ell,g-1)^jY\) terminates for each fixed packed list, and
  orders in successive quotients grow by a factor at most
  \(\ell\). Thus one may fix a sufficiently large **constant**
  order \(\ell^b\) for a quotient before using the finite-field
  character bound. One of the two moving vectors has that full
  orbit size because the equation expresses the third in terms
  of them.
* At the fixed prime \(p=\ell\), the determinant only gives
  \((g-1)^l\in\ell R'\) for bounded \(l\). This alone would
  not control the growing exponents. To get one fixed eligible
  prime \(r\ne\ell\) choose a finite list from outside the
  rationalized exceptions of reciprocal mass larger than the
  uniform exceptional bound for the valuation terms. At least
  one member qualifies infinitely often. Raising to a fixed
  multiple \(d\) kills the bounded valuation contribution at
  \(r\), the other local unit contributions, the finite torsion
  component at \(\ell\), and the lifting group. The surviving
  \(\lambda(r)^d\) is a power of \(g\) of unbounded order since
  the procyclic coordinate of a fixed rational prime \(r\ne\ell\)
  is nonzero. But \(r^d\in D_0\), so some **fixed** \(\ell^c\)
  kills \((\lambda(r)^d-1)v_i\) for all three original vectors
  and therefore its action on every packed module. For
  \(A=\lambda(r)^d-1\) this gives \(\ell^c A=0\) in \(R'\).
  Also \(A^l\in\ell R'\), hence \(A^{lc+1}=0\). The uniform
  binomial bound is now valid.
* Once both layers \(W,V/W\) are controlled, their common
  stabilizer \(K\) acts by \(1+A_q\) with \(A_qA_r=0\).
  Fixing the layer cosets in the eight slots gives an affine
  additive equation on the new increments. For infinite discrete
  groups extend characters from \(K\) by divisibility, using
  Haar disintegration of the restriction map if desired.
  Integration over coset characters first avoids any dependence
  on arbitrary choices in the squared cell estimate. This is
  precisely the condition needed in the rare-value argument.
* At positive-characteristic maximal ideals the residue one of
  the second ratio makes the square-relation operator a unit
  locally. One simultaneous solution with this unit shows that
  the total sum is torsion after localization, by the rational
  split. The rationalized action there is consequently controlled,
  so the mixed proposition applies. The later place lemma uses
  the two-term orbit argument for the minimum valuation and
  torsion-freeness of the ordered value group. A multiplicative
  section in the algebraic closure can indeed be chosen by
  compatible factorial roots on a rational basis of the divisible
  value group. The nonzero reduced equation comes after fixing
  the three valuations and dividing by a coefficient of minimum
  valuation. In characteristic \(\ell\) the valuation ring as
  module over itself is killed by \(\ell\), and a unit coefficient
  is faithful. The primary theorem therefore applies where the
  reduction is controlled.

### §§23–24. Affine constants and finite scalar characters

* The augmentation kernel criterion uses the ideal
  \(\epsilon(\operatorname{Ann}(w))\) in \(\mathbb Z\). Avoiding
  containment in every \(\ell\mathbb Z\) means that it contains
  one. Multiplication of two annihilators of augmentation one
  proves the uniqueness and compatibility of the canonical lifts.
  The resulting additive section extends by divisibility of
  \(\mathbb T\), hence is a translation of origin. When a ratio
  fixes a vector modulo \(W\), the affine increment on the
  stabilizer is a homomorphism into constants. The Bohr constraint
  applies after extending that homomorphism to \(D\).
* In the simultaneous augmentation tests, for each fixed
  \(\ell\) only the corresponding primary group contributes at
  that localization. Removing a finite union of summable
  exceptions bounds its order independently of the other
  components. An unbounded sequence of unit images thus gives
  \(\ell\to\infty\). The equation in
  \((g-1)Y/\mathfrak m(g-1)Y\) is nontrivial by Nakayama.
  For \(\ell\mid p-1\) the character estimate depends on the
  number of distinct roots, which stays bounded after clearing
  denominators by \(\ell\)th powers. For \(\ell=p\) the
  logarithmic derivative has a nonzero residue at 0 or 1 if
  the linear functional is nonzero. The remaining bounded
  exceptional slope classes cost \(O(1/p)\).
* In the graph argument, the two fibre bounds on \(H\) imply
  that among \(\gg_C p^3\) solutions
  \(x+ry=x'+ry'\), the ones with \(y-y'\) a nonunit number
  \(O(p^2(1+p/d))=o(p^3)\). Thus a representation using a unit
  denominator always exists for large \(p\). It gives the
  improved uniform constant for the sumset, independent of the
  initial \(C\), by boundedly many applications of the covering
  rules. Closure of the good set under the ring operations uses
  only one fixed larger constant, so the resulting subring is
  genuinely closed under arbitrarily many further additions.
  The element \((1,0)\) or \((0,p)\) then gives the required
  contradiction by counting distinct coordinates.
* For conductor \(p^k\), \(k\ge2\), the growing-\(p\) linear
  cell expansion is modulo \(p^k\). For fixed \(p\), the depth
  \(\lceil2k/3\rceil\) absorbs the bounded loss from the poles
  on the retained compact balls. The joint image on a cell is
  a coset of a subgroup of size tending to infinity. The
  preimage under the two \(b\)th power maps is a coset of size
  at most \(b^2M\). A line with all three coefficients nonzero
  meets it in at most \(1+b\sqrt M\) points, since an ordered
  pair of distinct intersection points is determined by its
  quotient.
* For a bounded-exponent reassembly, a prime-to-\(\ell\) element
  retains its order on \(V/\ell V\), since a map that is identity
  on this quotient has \(\ell\)-power order by the binomial
  argument. On a nonzero character space the coinvariants by
  the finite abelian \(\ell\)-group are nonzero because its
  augmentation ideal is nilpotent. At least one of the original
  three projected vectors survives as their orbits span. The
  simultaneous root version above thus applies with the common
  order \(|H^0|\). The \(\ell\)-parts use the fixed-order quotient
  for varying primes and the determinant argument at \(p=\ell\),
  now with a fixed exponent bound.

## Checks of later uses

### §§31–32. Maps with finite defect

* The weighted compact law follows from the weighted joining
  theorem on translations. For the joint compact test use the
  product of the two target groups and the homomorphism with the
  indicated components. Every character belongs to the spectral
  subspace \(\mathcal H\). The first ratio has Haar law on the
  image closure, independently of the second ratio. The quotient
  \(r_1/r_2\) also has full Haar law. Compact candidate lists for
  the integer-part terms need both lifts 0 and 1 over zero in
  the circle. They then have closed graphs, and every translation
  has only bounded carries. This gives the uniform bound in
  Lemma defatom for an arbitrary family of quotients.
* A real homomorphism evaluated on \(r_1\) escapes every fixed
  bounded interval under the weighted law unless it is zero.
  Gaussian integration can be used before the ultralimits by
  repeated reverse Fatou for bounded ordinary errors. If the
  real logarithm in the scalar equation escapes on both \(r_1\)
  and \(r_1/r_2\), solutions with the first modulus at least
  \(\epsilon\) have frequency zero. The two largest terms have
  comparable moduli. If the largest two are precisely the second
  and third, the first is bounded above by the fixed third,
  contradicting escape on \(r_1\) as well. Having an atom in
  the second closed graph forces a finite subgroup by the tangent
  lattice argument and multiplicative independence of the free
  defect generators. On an ordinary compact interval of slopes the
  resulting fractional logarithmic terms allow only finitely many
  branches. The analytic computation of §17 now applies.
* In the additive square test, the effective extra Fourier
  coordinates contain the phase of
  \((u_0(n)-c_N)/D_N-\sum_j k_{j,N}u_j(n)\). The remaining
  coefficients \(a_j/D_N-k_{j,N}\) can be chosen in \([0,1]\),
  so even if \(D_N\) tends to zero, the limiting phase has a
  finite closed list of candidates for each tuple of coordinates.
  Each Fourier mode of these coordinates is still a multiplicative
  phase times a constant. Hence the §15 graph argument and
  two-prime argument survive arbitrary finite errors.
* Lemma defmoving uses the order of limits correctly. For fixed
  \(r,L\), positive inner probability on a fixed finite set gives
  an ordinary triangular atom after fixing the remaining grid
  parameters. The two-term argument in §18 supplies one finite
  subgroup off a summable exceptional set. After quotienting,
  all sufficiently large primed contributions disappear in the
  indicated inner limits except the randomized \(q_2\) exponents.
  Any fixed finite list of primes above \(r\) would force a
  uniform law on its generated subgroup or a vanishing maximum
  atom in the infinite-order case. Thus the whole image above
  that first cutoff is finite in the quotient. Restoring the
  finitely generated defect subgroup leaves finitely many free
  coordinates to test. Their homomorphisms have the decomposition
  \(\alpha\log+u\) by §17. The drift from primes above \(Y\)
  in §4 is independent of the \(q_2\) exponents. A nonzero
  \(u(p)\) at even one \(p>r\) therefore prevents positive
  concentration on a bounded interval as \(K\) grows. The
  resulting free coordinates on \(D_{>r}\) are bounded up to
  fixed multiples of the logarithm. This also proves the discrete
  tightness on ordinary triangles required by §36.
* In §32 the subgroup cocycle extension is injective because the
  two adjoined free summands are distinct. Each augmentation
  ideal embeds under scalar extension by freeness over the
  subgroup ring and then by flatness of localization. On
  \(C/C_0\) the group \(\Gamma/B\) acts by automorphisms. Every
  sum of monomials of nonzero augmentation acts invertibly since
  a lift is a sum of principal units with nonzero residue. This
  suffices for the localized group-algebra argument, even if the
  individual scalars of \(B\) differ from 1 in the original
  ring. In the square case the three residues of the coefficients
  agree by infinitely many distinct slopes. Hence §16 does
  apply after quotienting by the ideal generated by the defects.
  The residual map is the square homomorphism over the same
  characteristic-zero residue field.
* The simultaneous-localization argument never needs countable
  additivity for the weighted frequencies. It applies Lemma
  defatom on each finite product with a constant independent of
  the product and then separates finite lists. A fixed pair
  \(q,t\) with identical ordinary and normalized data exists by
  finiteness. The polynomial in the two monomial actions given
  there separates the ordinary and normalized components inside
  the original rational vector space. Once the first ordinary
  component vanishes the formula for the reconstructed second
  and third vectors makes the projected equation hold at every
  solution in the normalized product.

### §36. Characteristic-\(\ell\) applications

* For the scalar argument, finitely many ordered valuations detect
  the free defect group because at each step a surviving nontrivial
  element is transcendental over the prime field. On a valuation
  where the second and third terms alone achieve the minimum, the
  preceding tightness conclusion permits fixing both valuations
  on a dense ordinary subfamily. A compatible inverse on the free
  defect group extends by divisibility of the multiplicative group
  of an algebraic closure. After removing this factor only finite
  torsion defects remain, absorbed by lifting the quotient map on
  primes. Thus the scalar hypothesis is used on a fixed
  homomorphism with fixed coefficients. The two applications of
  Lemma defmoving then give one fixed atom in the first ratio.
* In Lemma torsionprincipal the base case is exactly §21 for a
  module killed by \(\ell\), with trivial residual action. Each
  independent exponent in \(q_1\) has order growing in \(r\)
  as an interval of choices. Given \(q_2\), the summable
  exceptional contribution leaves only a bounded number of
  possibilities for the first orbit value, outside vanishing
  probability. This rules out an infinite first orbit group.
* For finite defects, \(C/C_n\) admits the augmentation-localized
  action for the same reason as in §32, here over
  \(\mathbb F_\ell\). Although \(B/B_n\) grows with \(n\), the
  first orbit obtained at that level is finite. Its uniform bound
  comes from applying Lemma defatom to the two original maps on
  the original module modulo \(C_n\), where the defect list is
  fixed. Thus the orbit modulo \(J=\bigcap C_n\) is finite.
  If \(B\) has torsion image modulo the stabilizer there, it
  has bounded \(\ell\)-power exponent. For large \(n\), the
  equality \(B_{n+1}\cap\Gamma_2=(B_n\cap\Gamma_2)^\ell\)
  follows from bounded torsion in the finitely generated quotient
  \(B/(B\cap\Gamma_2)\). The geometric sum of \(\ell\) powers
  then acts trivially on \(C/J\) and sends \(C_n\) into
  \(\mathfrak m C_n\). Thus \(J=C_{n+1}\) eventually and
  Nakayama gives \(J=0\). In the other case a rational functional
  detecting a nontorsion defect gives genuine rank descent.
  Adjoining a possibly inseparable root by a monic polynomial
  and localizing at the stated maximal ideal remains faithfully
  flat. Any two choices of such a root have torsion quotient, so
  a rational functional has a unique extension to them.
* When the first vector has zero reduction but still has a
  nonzero coefficient \(b\) relative to the second in the cyclic
  module, the use of a divisible group containing the additive
  residue field is necessary in positive characteristic.
  Multiplication by \(b\) gives an isomorphism of the residue
  field with \((b)/\mathfrak m(b)\) by Nakayama. The extension
  of the additive first-order map into the divisible group then
  preserves the distinction between all residual first values.
  The two moving-set applications exclude this possibility.

### §37. The scalar reduction and the new face argument

* The two-rotation argument of §15 applies to varying scalar
  homomorphisms and coefficients. The eight residual forms have
  nonzero values, so solving for the first value is a valid
  pointwise witness also when \(\ell=2\). The map \(V\) built
  from the seven kernels has rational rank two, with a fixed
  denominator-clearing right inverse. Each point has at least a
  constant times \(N^5\) distinct integer lifts in a box of side
  \(O(N)\), as required by the proposed face theorem.
* The corollary to that theorem would apply to **any** fixed
  characteristic-\(\ell\) field. If a homomorphism fails the
  finite-value property then it is diffuse by §21 finiteatom.
  In fact if the subgroups supplied by that lemma have order
  at most \(M\), they lie in the common finite group of roots
  of \(X^{M!}-1\) in an algebraic closure. This observation also
  allows a direct use in §36 once the genuine homomorphism has
  been obtained.
* I checked the calibration, recentering with fixed additional
  positions, two-prime overlap and change of coordinates in the
  generic sample. The \(t_j\) are free coordinates when the
  initial \(X,T,\mathbf a\) and the unused coordinates of each
  \(h_i\) are frozen. The new ordinates \(z'_j\) remain
  independently variable by an injective bounded dilation.
  Each function missing a whole \(h_i\) still misses the
  corresponding changed coordinate. In the comparison of three
  independent directions, the other two changed coordinates can
  be frozen at a cost preserving density. In the addition
  calculation, the fixed positions \(a_{il}\) make the right
  side of the probe identity use an ordinate independent of all
  the \(h_i\). Without this fact one would need a further
  independence assertion.
* The [abelian group configuration theorem of Bays and Breuillard,
  Theorem 3.3](https://arxiv.org/pdf/1806.03422#page=18) allows
  arbitrary algebraically closed fields by §3.0.1. The rank
  formula in the slope lemma supplies the six collinear triples
  and joint independence for every required noncollinear triple.
  The ratio of relative field degrees counts inseparable parts
  as well and telescopes exactly. In particular, a uniform bound
  on the two degrees for simultaneous dilations contradicts
  positive \(p\)-valuation in each axis regardless of how close
  the two large primes are. This is an interface check of the
  new argument, beyond the main arithmetic scope of this review.
* In the positive lower density consequence it is possible to use
  a single subsequence of innermost sizes for all the fixed grids.
  After choosing an ergodic component with ordinary triangular
  means \(\epsilon_j\to0\) at \(N_j\), take
  \(D_j=\min(\sqrt{N_j},\epsilon_j^{-1/4})\), using \(+\infty\)
  for the second term at a zero mean. Then \(M_j=\lfloor
  N_j/D_j\rfloor\) tends to infinity and the image of each fixed
  grid of side \(M_j\) fits eventually in the triangle of side
  \(N_j\) on the support of its weights. Its weighted mean is
  \(O_{Q,L}(D_j^2\epsilon_j)=o(1)\). This removes any question
  about whether the innermost ultrafilter can vary with the grid.

### A shorter proof of the uniform ratio bound in the slope lemma

The ultraproduct and group scheme descent for a uniform bound on
the degrees in the original group configuration can be entirely
omitted. Take **any** group and three points supplied by the
configuration theorem and keep the third-direction and projective
intersection arguments. Write \(k\) for the algebraically closed
base after adjoining the independent parameters used there. For
every \(n\ne0\) put
\[
 Y_n=X_{ne_1},\quad Z=X_{e_2},\quad U_n=X_{e_2-ne_1},
 \qquad L_n=\operatorname{acl}(k,U_n).
\]
The fields \(L_n\) contain both \(B-nA\) and
\(X_{ne_1-e_2}\), by the projective identities. The rank formula
and \(n\ne0\) give that \(L_n\) is independent of
\((Y_n,nA)\) and also independent of \((Z,B)\), separately over
\(k\). Consequently
\[
 R_k(Y_n,nA)=R_{L_n}(Y_n,nA),
 \qquad R_k(Z,B)=R_{L_n}(Z,B).
\]
This uses linear disjointness of independently generated fields
over an algebraically closed base. For example, the joint generic
point lies on the product of the two irreducible loci by dimension,
so the tensor map is injective. This argument applies to every
finite collection of elements of \(L_n\), giving the equality of
field degrees even in the presence of inseparability.

Over \(L_n\) one has \(L_n(nA)=L_n(B)\) by translation by
\(B-nA\). Also the two addition witnesses with index identities
\[
 ne_1+(e_2-ne_1)=e_2,\qquad e_2+(ne_1-e_2)=ne_1
\]
give
\[
 d_{L_n}(Z\mid Y_n),\quad d_{L_n}(Y_n\mid Z)\ \le D^r.
\]
All four tuples \(Y_n,Z,B,nA\) are interalgebraic over \(L_n\).
Multiplicativity of the ratios gives
\[
 \begin{aligned}
 R_k(Y_n,nA)
   &=R_{L_n}(Y_n,Z)\,R_{L_n}(Z,B)\,R_{L_n}(B,nA)\\
   &=R_{L_n}(Y_n,Z)\,R_k(Z,B).
 \end{aligned}
\]
The possibly large factor \(R_k(Z,B)\) is identical for every
\(n\). Consequently it cancels exactly when the values \(n=q\)
and \(n=p\) are compared. Thus
\[
 R_k(Y_q,Y_p)=
 \frac{R_{L_q}(Y_q,Z)}{R_{L_p}(Y_p,Z)}\,(p/q)^{2r-t}
 \quad\text{with}\quad C_0=D^{2r}.
\]
Here \(t\) denotes the dimension of the torus in the affine
subgroup, as in the draft. The structure and degree calculations
used in this last line are supported by
[Milne, Algebraic Groups, Theorem 8.27](https://www.jmilne.org/math/Books/iAG2022.pdf#page=165),
[Corollary 16.15](https://www.jmilne.org/math/Books/iAG2022.pdf#page=340)
and [Milne, Abelian Varieties, Theorem 7.2](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=39).

## Further consequence of the theorem on face functions

The argument of §37 gives a stronger exclusion of algebraic
relations involving a linear factor and any finite list of
multiplicative functions on the hypotenuse. Here are a statement
and proof independent of the reassembly arguments.

**Corollary.** Let \(k_N,f_N\) be as in the theorem on face
functions, with \(f_N\) diffuse. Let \(L\) be a nonzero integral
binary linear form and \(L_1,\ldots,L_a\) any fixed finite list
of integral linear forms each independent of \(L\). For each \(N\)
allow arbitrary functions \(G_{j,N}\colon\mathbb Z\to k_N\), and
let \(\psi_{1,N},\ldots,\psi_{s,N}\colon D\to k_N^\times\) be
homomorphisms, where \(s\) is fixed. On no dense family of
nonzero \((m,n)\) can \(f_N(L(m,n))\) be determined algebraically
by the list
\[
 \big(G_{j,N}(L_j(m,n))\big)_{1\le j\le a},\qquad
 \big(\psi_{k,N}(m^2+n^2)\big)_{1\le k\le s}.
\]
Determination here requires bounded total degree, with the
specialized polynomial in the target nonzero at every point.

**Proof.** First take \(s=0\). Adjoin constant auxiliary
functions on two further forms independent of each other and
of \(L\) if necessary. Write \(a\) for the enlarged length.
Choose the vectors \(v_j\in\mathbb Q^2\) by
\(L(v_j)=1,\ L_j(v_j)=0\). Then the map
\(V(t)=\sum_j t_jv_j\) has rank two. For one fixed positive
integer \(M\), every \(w=(m,n)\) in the dense family has
\(\gg N^{a-2}\) distinct integral lifts \(t\) in a box of
side \(O(N)\) satisfying \(V(t)=Mw\), by the right-inverse
and integral-kernel construction of §37. In the witness
substitute
\[
 f_N(L(w))=\lambda_N(M)^{-1}f_N\left(\sum_j t_j\right),
 \qquad G_{j,N}(L_j(w))
   =G_{j,N}\left(\frac{L_j(V(t))}{M}\right).
\]
The second expression ignores \(t_j\), extending it arbitrarily
at nonintegral arguments. The first substitution is by a nonzero
scalar, preserving the nonzero specialized polynomial. This is
impossible by the theorem on face functions.

For \(s>0\), work on a putative dense family of witnesses. We
can find fixed Gaussian integers \(\alpha_0,\ldots,\alpha_s\)
of distinct odd prime norms \(p_i\), all larger than the squared
Euclidean lengths of the coefficient vectors of the given forms,
such that \(\alpha_i z\) belongs to that family for all \(i\)
on \(\gg N^2\) points \(z\) on a subsequence. Indeed take one
prime over each of a large finite set of split primes and repeat
the Chinese remainder mean and variance argument of §15. The
sum of the sizes of the preimage sets can be made greater
than \(s+1\) times the size of their common surrounding box
by taking the reciprocal sum sufficiently large. The number
of primes under consideration is fixed, so on a dense family
at least \(s+1\) preimages overlap. Fix the indicated indices
by pigeonholing.

For \(i\ne i'\), the rotated form \(L(\alpha_i z)\) cannot be
proportional to \(L'(\alpha_{i'}z)\) with \(L'\) any of the
given forms, including \(L\) itself. Proportionality would make
\(p_i\|L\|^2/(p_{i'}\|L'\|^2)\) a rational square, contradicted
by its valuation at \(p_i\). For \(i=i'\) the target and the
auxiliary forms remain independent by invertibility.

Each of the \(s+1\) targets \(f_N(L(\alpha_i z))\) is determined
by the rotated auxiliary values and the same \(s\) elements
\(\psi_{k,N}(|z|^2)\), since
\[
 \psi_{k,N}(|\alpha_i z|^2)=\psi_{k,N}(p_i)\psi_{k,N}(|z|^2).
\]
Apply observation 3 in §37 with the rotated auxiliary values and
the coefficients recorded. On a further dense family one target
is determined by the remaining targets and the rotated auxiliary
values alone, with bounded degree. All these data are now
single-variable functions on forms independent of that target.
This contradicts the case \(s=0\). \(\square\)
