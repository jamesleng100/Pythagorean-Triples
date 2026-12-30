# Citation and analytic dependency audit

I checked the versions of finite-colours.tex beginning with SHA-256
6983b306 (older algebraic-group proof) and ba6b03c2 (group-free,
uniform defects). The intermediate root-merged.tex begins e7d1793c.
Line references below are to ba6b03c2 unless otherwise noted.
These notes concern the precise outside inputs, separately from
the correctness of the full argument.

## Bottom line

| Outside result | Purpose | Scope check |
|---|---|---|
| Fr Proposition 4.1 and Proposition 5.4(iii), Corollary 5.5 | Aperiodicity and the pretentious factor | General actions. Optional internal proof in review-inline.py |
| FKM2 Theorem 3.1 | Product of four split factors and one norm | Fixed phases, grids, sectors. Optional internal proof in review-inline.py |
| FH Theorem 1.1 | Replace phases in all linear-form estimates | Uniform in phases and cutoff. Used in every checked version |
| BGS Theorem 2.1 | Finite subgroup from atom mass and exceptional prime control | Uniform. Replaced by primary-root.py or review-atoms-bessel.tex |
| Ordinary PNT and PNT in progressions | Log-window comparisons, prime and character distinctions | Fixed windows, fixed moduli. Replaced by review-scales-elementary.tex |
| OpenAI Proposition 4.8 and Lemmas 5.1, 5.3 | Conditional operator-square argument | Reproved in §§5–7 |
| Kechris 18.10 | Enumerate normalized exact lines | Countable Borel sections |
| Engler–Prestel | Extend valuations | Stacks 00IA suffices |
| Furstenberg–Katznelson Theorem A | Finite multidimensional configurations | Standard shift-compactness passage, fixed patterns |
| Stacks 05P3, 07P2, 031W | Independence and Frobenius calculations | All hypotheses met |

I found no external hypothesis imposing finiteness of the generating
primes, a growing modulus, an Elliott-type conjecture, a uniform
rate in the sector, or an unproved irreducible-form estimate.
The new draft uses two general uniform inputs from multiplicative
number theory, Frantzikinakis–Host Theorem 1.1 and the large-average
implication of Halász. Its two additional direct inputs from Fr and
FKM2 concern fixed spectra and can both be proved inside the paper
from later lemmas. The only citation correction I recommend in §2
is to replace “§4.1” of Fr by “Proposition 4.1 in §4.2”.
The full proof of §2's aperiodicity and the two routes to the
pretentious factor are independent of the order of the later
arithmetic applications.

I wrote optional replacement passages in review-analytic-reduction.tex.
A second independent proof in review-atoms-bessel.tex bypasses Halász
in ba6b03c2 by using Hilbert-valued Bessel at primes and semiprimes.
It improves the bound on the finite subgroup to order at most
$1/\delta$, with a constant depending on $\delta$ for the exceptional
reciprocal sum. It still uses the ordinary prime number theorem
on fixed-width multiplicative intervals. Together with the optional
§2 passages, the remaining deep multiplicative input would be
Frantzikinakis–Host alone. This is an option for checking robustness,
not required to apply the existing citations.

## Aperiodicity, spectral factors and fixed triple cancellation

* Lines 138–155. The key equivalence is in
  [Frantzikinakis, Proposition 4.1](https://arxiv.org/pdf/2503.15175#page=15).
  Definition 4.1 on the previous page defines aperiodicity by
  all fixed arithmetic progressions, with its complement called
  pretentious. Proposition 4.1 equates pretentiousness for completely
  multiplicative functions with finite distance to a Dirichlet
  character times an Archimedean character. The manuscript's sum
  away from the conductor agrees up to a factor two, and the omitted
  primes contribute a finite amount. Proposition 5.4(iii) and
  Corollary 5.5 concern general multiplicative actions. The paper's
  group action restricted to positive integers meets those hypotheses.
  Density under Lipschitz truncations follows by truncating each
  approximating vector, since these operations commute with Koopman
  transforms. For the factor step, constants belong, the bounded
  part is a self-adjoint algebra and bounded monotone limits stay
  in the closed spectral subspace.
* An independent check is to take $Q=M!$, $a=b=1$ in the draft's
  own concentration lemma for $P_1$. The tail phase on $2uv$
  is the product of independent copies of the tail on $u$.
  Small variance for the product forces small variance for each
  copy by $1-|\mathbb E W|^2\le 1-|\mathbb E W|^4$. Restricting
  to the last $\delta N$ points costs $O(1/\delta)$ in variance,
  and the archimedean phase on that interval has oscillation
  $O_t(\delta)$. Outside the pretentious set the interval mean
  vanishes for each fixed $\delta,M$. Integrating the variance
  recovers the spectral characterization needed for the factor.
  The subsequent coset projections and subalgebras follow by
  multiplying by a single eigenfunction on an auxiliary circle
  rotation. No conditional probability over the Borel quotient
  of the full dual is required.

* Lines 321–332 invoke
  [Frantzikinakis–Klurman–Moreira, Theorem 3.1](https://arxiv.org/pdf/2407.08360#page=12).
  The precise input uses fixed completely multiplicative functions
  bounded by one. The four linear forms $u,v,u-v,u+v$ are
  pairwise nonproportional. The quadratic $u^2+v^2$ has nonsquare
  discriminant $-4$. Reorder the linear forms so the first carries
  an aperiodic phase. One exists since $\xi_1\xi_2\xi_3=1$
  rules out both legs being pretentious if any factor is outside.
  Even extension causes no issue on the positive sector. In §1.5
  of that source, $\mathbb Z_+$ includes zero. The allowable
  homogeneous convex set includes every specified ratio interval
  in the positive quadrant. Grid refinement by a fixed congruence
  gives the same step in both coordinates and only $O(N)$ changed
  boundary points after reindexing. The unnormalized version in
  the source suffices because the original sector has positive
  limiting area. Every application to a distribution of characters
  uses pointwise convergence and bounded dominated convergence,
  or successive reverse Fatou before any ultralimits.
* The direct Gaussian-prime check in review-analytic-reduction.tex
  uses the reciprocal sum over primes $1\bmod4$ only to choose a
  large **fixed** family before $N\to\infty$. There is no sector
  restriction on the chosen prime arguments. Off-diagonal
  intersections of rotated polygons with zero area are negligible,
  and any nonempty interior gives eight pairwise nonproportional
  lines by the argument in the derivative proof. One of the eight
  phases is fixed aperiodic. The linear-forms replacement lemma
  depends only on the FH decomposition, not on FKM2 or any spectral
  result. This gives another unconditional proof of the exact
  cancellation needed here.

## Uniformity of the linear-forms argument

* Lines 2156–2235 require the uniform version of
  [Frantzikinakis–Host, Theorem 1.1](https://arxiv.org/pdf/1403.0945#page=2).
  The class is all multiplicative functions of modulus at most
  one. For integer $s\ge2$ and a target error, the step $Q$,
  variation constant $R$ and lower threshold on the interval
  length all depend only on these parameters. The theorem is an
  exact sum of a structured part of modulus at most one and a
  remainder small in the cyclic $U^s$ norm on precisely that
  interval. It applies to phases changing with $N$, including
  primes tending to infinity, arbitrary finite group characters
  and the family of characters used for the finite-defect
  thickening. No bound on conductors or defect sizes is needed.
  Applying only a pointwise structural result for one fixed
  multiplicative function would leave this step unsupported.
* For each tolerance the polygonal cutoff is approximated by
  boundedly many torus Fourier modes on a prime ambient group
  $M\asymp N$, with uniform coefficient-sum bound. The fixed
  large lower multiple of $N$ makes all actual form values in
  $[M]$, allows centered representatives of the ambient input
  box, and avoids the finitely many nonzero determinants. Varying
  ratios $M/N$ lie in a compact interval so the boundary-strip
  and Fejér approximations can be made uniformly. The normalization
  $M^2/N^2$ is bounded. On replacing one nondesignated phase,
  two other linear forms absorb any additive Fourier mode over
  the prime field. This is possible for $d\ge3$ even if one of
  those two forms is the designated restricted test. All the
  remaining factors in that telescoping term have modulus at
  most one. Repeated Cauchy–Schwarz in the other $d-1$ kernels
  gives precisely the stated cyclic norm because each kernel
  surjects onto the chosen form coordinate.

* The variation bound concerns progressions inside $[M]$. There
  is no appeal to periodic smoothness across the endpoints. On
  each residue modulo $Q$, telescoping along intervals of length
  $c_\epsilon M$ gives uniform step approximation. The cells
  are independent of the phase. Absolute values after conditioning
  on a cell remove its coefficients, so choosing approximants
  separately for each character causes no measurability issue,
  even for a continuous character average. In the rare-value
  estimate the residual second moment involves the same varying
  label on two copies and applies on a set of size $O(N^2)$.
  The second input then has $O(\eta N)$ choices for its form
  value and each value has $O(N)$ preimages. This gives the
  required $O(\sqrt\eta)$ contribution.
* Lines 2329–2376 use the same replacement twice, once before
  and once after changing the designated test to its own residue
  average. Choose common cell moduli only after all earlier
  approximations, then multiply by the absolute nonzero coefficient
  in the free direction. Slicing a bounded polygon this way gives
  boundedly many progressions on that modulus for each fixed value
  of the other coordinate. The assumed $o(N)$ over intervals thus
  gives $o(N^2)$ for each fixed approximation. On fixed congruence
  restrictions, finite Fourier expansion and rounding the frequency
  to a nearby multiple of $1/M$ leave an extra bounded-frequency
  weight on the input box, covered by the same approximation.
  This justifies the two assertions of the replacement lemma.
* Minor scope edit. §11 fixes $d\ge3$ explicitly. The new opening
  to “Primes tending to infinity” on lines 2767–2772 omits that
  lower bound before invoking the lemma. All substantive uses have
  four or eight forms. Either carry $d\ge3$ across or add that
  fewer forms are padded by constant tests after splitting the
  polygon along auxiliary lines and correcting their signs. This
  is a one-line interface clarification.

## Halász, drift and prime estimates

* Lines 1627–1652 use
  [Balog–Granville–Soundararajan, Theorem 2.1](https://dms.umontreal.ca/~andrew/PDF/MultAPs.pdf#page=8).
  The class explicitly includes multiplicative functions bounded
  in modulus by one, so Dirichlet twists with zeros are allowed.
  A mean of modulus at least $\delta$ allows a fixed
  $T\gg_\delta1$ making the tail smaller than $\delta/2$.
  The maximum over $|t|\le T$ forces bounded pretentious
  distance at that cutoff, uniformly for moving phases.
  For unit phases twice the squared distance is exactly the
  prime sum in the draft. Finitely many zero primes add bounded
  cost and may be omitted.
* In the finite group proof, Fourier inversion gives a set
  $A$ of good characters of density $\gg_\delta1$. On a shortest
  path in $AA^{-1}$ the translates by every second prefix of
  $A$ are disjoint, since intersection would shorten the path.
  Thus every element in the generated subgroup has a uniformly
  bounded exponent witness by the triangle inequality. Choosing
  one witness of maximum absolute value gives $|2t-t'|\ge|t|$
  for the witness $t'$ at the square. The bound
  $\sum_{p\le N}(1-\Re p^{is})/p\ge\log(1+|s|\log N)-O(1)$
  for bounded $s$ follows from $\sigma=1+1/\log N$ as written.
  Explicitly the primes beyond $N$ contribute $O(1)$ by
  $\pi(x)\ll x/\log x$, the weight change below $N$ costs
  $O(\sum_{p\le N}(\log p)/(p\log N))=O(1)$, and the higher
  Euler factors are absolutely summable. The sum-integral
  comparison gives
  $|\zeta(\sigma+is)|\le|\sigma-1+is|^{-1}+O(1)$ on this
  bounded range. Consequently $|s|\ll1/\log N$ and removing
  this twist costs $O(1)$ by Chebyshev. No uniform PNT remainder
  is needed. The older 6983b306 version used an equality with
  an $O(1)$ remainder, justified by partial summation with the
  classical PNT error, though this weaker lower bound suffices.

* Lines 2939–2957 are the second use of Halász. If interval
  cancellation fails on a fixed congruence, divide out the gcd
  of residue and modulus and take a Dirichlet twist witnessing
  a large interval sum on the units. Subtracting two initial
  sums gives one of size $\gg N$ at a cutoff comparable with
  $N$. Changing the prime cutoff back to $CN$ costs $O(1)$.
  The auxiliary map $f_N$ differs only on the designated
  exceptional primes, of bounded reciprocal sum. The restriction
  of any violating character to $F$ may be fixed along a
  subsequence. Thus raising to a **fixed** common power kills
  this restriction and the Dirichlet twist. The prime lower
  estimate above forces $|t|=O(1/\log N)$, so removing the
  power is harmless. The remaining distance between values
  in a fixed finite group of roots has a positive separation.
  The exceptional reciprocal sum for that character is bounded,
  contradicting the definition of the unstructured case. The
  second conclusion in review-atoms-bessel.tex substitutes
  directly at this step. No bounded-order hypothesis is needed
  on the full variable quotient $H_N$.
* Lines 2378–2447 use only single-prime orthogonality, complete
  multiplicativity, a diagonal subsequence, the ordinary prime
  number theorem and the fixed-exponent uniqueness above.
  At each fixed real $s$, the centered indicators of divisibility
  by any finite list of primes have limiting diagonal Gram
  entries $(1-1/p)/p$. Their scalar products with $f_N$ tend
  to $(f(p)B(s-\log p)-B(s))/p$, giving precisely the displayed
  Bessel bound. Small error outside a finite reciprocal sum
  at any finite set of shifts follows by Markov's inequality.
  Any two log windows of fixed width at $j,j+h$ have comparable
  reciprocal mass $1/j$; bounded overlap and divergence of
  $\sum_j1/j$ give simultaneous good primes. Discard the
  finitely many primes dividing the Dirichlet modulus, so the
  ratio of prime values really is a unit phase.

* The limit identity gives $B(s)=B(0)e^{its}$ if any $B$ is
  nonzero, by continuity. In the untwisting step the scaled
  cumulative function has density $(1+it)B(0)x^{it}$ on
  $(0,C]$. Partial summation on $[\epsilon,C]$ and the trivial
  bound on $[0,\epsilon]$ justify integration against $x^{-it}$,
  uniformly over subintervals by boundedness. The fixed-character
  independence of exponents uses only multiplication of finitely
  many convergent prime sums and fixed-integer powers. Divisibility
  of the additive reals extends the functional on the subgroup
  of contributing frequencies to the full countable dual.
  Peter–Weyl here reduces to density of trigonometric polynomials
  on a compact abelian group.
* Lines 2784–2801. If the homomorphism images are eventually
  trivial at every fixed prime then every character sequence
  converges pointwise to one. A twisted moving phase exhibiting
  nonzero limiting mean therefore requires the **fixed** twisting
  character to have finite prime distance to $n^{it}$. Its finite
  order forces $t=0$, then uniqueness gives a principal character.
  Inclusion-exclusion for the finitely many primes of the modulus
  gives its twisted mean as the unit-density multiple of the
  unweighted mean, including when this last mean vanishes.
  This proves the claimed residue-average property with no
  restriction on the moving primes or rate of their escape.
* Lines 2985–2996 require the elementary interval bound for a
  nonprincipal character of prime modulus $p$. For each fixed
  residue class modulo $q$, large $p$ is coprime to $q$ and
  reindexing gives an ordinary character on a translated interval.
  The complete additive Fourier coefficients have modulus
  $\sqrt p$ away from zero and vanish at zero. Summing the
  geometric-series bounds gives $O(\sqrt p\log p)$ over all
  intervals of length $O(p)$. The multiplicative extension
  changing the value at $p$ affects at most $O(1)$ terms there.
  Splitting by signs and ignoring the zero lines reduces to
  precisely the fixed polygons in the replacement lemma.

## Other essential outside results

* The finite multidimensional Szemerédi statement follows from
  [Furstenberg–Katznelson, Theorems A and B](https://www.cs.umd.edu/~gasarch/TOPICS/vdw/ergodicsz.pdf#page=1).
  If a finite bound failed, average the shifts of the indicator
  of the counterexample set in successively larger boxes. A weak
  limit on the two-symbol $\mathbb Z^m$ shift is invariant by
  negligible boundary, with the origin cylinder of positive mass.
  Theorem A applied to the commuting shifts by the prescribed
  integer vectors yields a positive common time and a positive
  cylinder intersection, contradicting avoidance for every
  sufficiently large finite box in the sequence. Include the
  identity shift to preserve the origin. The manuscript supplies
  the Varnavides counting argument and the extension to several
  columns itself. The positive scale is at most the box length
  for any nontrivial pattern containing zero.
* Kechris Theorem 18.10 is the usual Lusin–Novikov enumeration
  theorem, also stated with this numbering in
  [Kanovei, Sabok and Zapletal, Fact 2.3](https://api.pageplace.de/preview/DT0400.9781107439535_A23761015/preview-9781107439535_A23761015.pdf#page=24).
  The Hilbert fields are coordinatized in a fixed separable
  $\ell^2$ after deleting a measurable null set. The graph of
  normalized exact triples is Borel there by measurable finite
  approximations and continuity of the trilinear form from
  pair independence. Sections are countable through orthogonality
  and uniqueness of partners. The second use is the Borel support
  graph of the mixed conditional line law, also countable. In fact,
  one can restrict to small balls on which every section has at
  most one member, by uniform separation of the normalized lines,
  and apply just the injective Lusin–Souslin theorem.

* The valuation extension at line 2064 follows directly from
  [Stacks, Tag 00IA](https://stacks.math.columbia.edu/tag/00IA).
  Given a nonidentity element $x$ in the free summand, it is
  transcendental over $\mathbb F_\ell$ since every nonzero
  algebraic element has finite multiplicative order. Take
  the local subring $\mathbb F_\ell[x]_{(x)}$ inside $k$ and
  dominate it by a valuation ring with fraction field $k$.
  This gives $v(x)>0$, exactly what the proof requires. There
  is no need to require that the extended valuation have value
  group $\mathbb Z$ or be surjective onto the rationals. The
  rank descent uses only torsion-freeness of the ordered group.
  The Engler–Prestel reference is appropriate for the usual
  extension theorem. I verified the needed statement in Stacks.
* The updated group-free proof links to the correct three Stacks
  statements. [Tag 05P3](https://stacks.math.columbia.edu/tag/05P3)
  gives integrality of products over an algebraically closed
  field. Independence gives injectivity into the specified common
  field by the dimension comparison in the text, also for the
  algebraic closures by finite generation and passage to unions.
  [Tag 07P2](https://stacks.math.columbia.edu/tag/07P2)
  is the differential criterion for an $\ell$-basis in arbitrary
  positive characteristic. Separable algebraic extension preserves
  that differential basis, as follows at finite stages by implicit
  differentiation of the separable minimal polynomials and then
  by taking unions. [Tag 031W](https://stacks.math.columbia.edu/tag/031W)
  identifies the kernel of the differential with the Frobenius
  image over a perfect field. The base here is algebraically
  closed and hence perfect. Detailed verification of the remaining
  field arguments is in review-frob.md.

* The old 6983b306 version additionally used
  [Bays–Hils–Moosa, Theorem C.2](https://arxiv.org/pdf/1502.06521#page=30)
  for the six simultaneous interalgebraic points and
  [Bays–Breuillard §3.0.1](https://arxiv.org/pdf/1806.03422#page=18)
  for the specialization to algebraically closed fields.
  The latter's three-point theorem alone would not give the
  six points. The cited pair together supplies the output
  needed in the old argument. The older degree computation also
  uses [Milne, Theorem 8.27](https://www.jmilne.org/math/Books/iAG2022.pdf#page=165),
  [Corollary 16.15](https://www.jmilne.org/math/Books/iAG2022.pdf#page=340)
  and [Abelian Varieties, Theorem 7.2](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=39)
  for the connected group structure and prime-to-characteristic
  torsion. The exact scope and applications were checked in
  review-65.md. These dependencies disappear in ba6b03c2.
* The portions using Nakayama's lemma require only finitely
  generated ideals or modules. The rank filtration in characteristic
  zero uses subgroups of a finitely generated abelian group, whose
  difference ideals are generated by a finite set of differences
  via the product identity. The local algebra itself need not
  be Noetherian there. The distinct-values reduction at lines
  3019–3035 does use Krull intersection. At a fixed $N$ the
  localized subring generated over the prime field by the finite
  coefficient and prime data is Noetherian, localizing at the
  contraction of the given maximal ideal. The two vectors generate
  a finite module over it. A finite list of orbit differences
  survives a common high power quotient. No global Noetherian
  hypothesis on the original ring or module occurs.

## Attributions and self-contained arguments

* The [Heule–Kullmann–Marek threshold](https://arxiv.org/pdf/1605.00723#page=2)
  is exactly 7825. The identity used in
  [Leng's introduction](https://arxiv.org/pdf/2609.34676#page=1)
  and [Wesley's equation (1)](https://arxiv.org/pdf/2609.39063#page=2)
  is the manuscript's sign identity in the no-monochromatic case.
  [Leng's §§2–3](https://arxiv.org/pdf/2609.34676#page=3)
  give the same two independent exponent boxes, powers in $Q$,
  modular prescriptions and logarithmic weight in exactly the
  same order of limits. The ratio averages are used by the
  manuscript independently of the binary sign identity.
* [FKM on pairs](https://arxiv.org/pdf/2309.10636),
  [Frantzikinakis–Mountakis on pretentious systems](https://arxiv.org/pdf/2508.09778)
  and the [Davis–Codex prime approximation argument](https://itsdavis.com/solved-conjectures/results/pythagorean-averages/prime-approximation/)
  are method/context references in this standalone proof.
  The single equivalence class on the last page is defined
  using distance between the two phases themselves. The manuscript
  works with a coset of all pretentious phases and proves the
  stronger finite cell approximation it needs.
* [Austin, Theorem 3.11 and Lemma 3.12](https://arxiv.org/pdf/0905.0518#page=16)
  inspire the sated extension procedure. The manuscript proves the
  needed extension property separately, with its own category
  and four conditional-expectation fields. The theorem concerning
  idempotent classes is not used as a black box.

* I compared §§5–7 with the 23 September 2026
  [OpenAI Rokhlin paper](https://github.com/openai/math/blob/main/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf),
  available locally as /tmp/pt_root_oai.pdf. Proposition 4.8
  gives the common-exact-line conclusion and the intertwining.
  Lemma 5.1 uses independent crossings and the averaged projection
  to force all active lines exact. Lemma 5.3 is the counting
  lift and the transition identity under independent columns.
  Here the manuscript repeats the operator argument and proves
  the weighted, restricted-component transition identity directly.
  It needs independence of the specified two columns for that
  identity. The original single-transformation multiple-mixing
  theorem itself is not used. I checked those hypotheses and
  their disintegrations separately in review-components.md and
  review-layouts.md.

## Further simplification under review

The new primary-minimal.tex and primary-additive.tex also pass
the interface checks. Uniform cardinality of the quotient orbit
comes from the finite-list version of the weighted atom lemma
applied on the original solution event. The intersection of all
admissible submodules remains admissible by finite separation.
Using both generators for $\Gamma_1$ makes $c_1(\Gamma_1)$
lie in $J$ and permits both cocycles to descend after quotienting
by $C'$. The group-ring map from the smaller augmentation-localized
ring to the larger one is local and flat by freeness over the
subgroup and localization, hence faithfully flat. This retains
the injection of $C/C'$ on extending scalars. The two graph
quotients adjoin the desired vectors without identifying any
previous module elements. Finiteness modulo $C'$ on a positive
event gives global finiteness modulo $C'$ by the atom lemma.
Thus $J=C'$ is finitely generated. The final reduction works
over any abelian target of the cocycles by a divisible embedding,
the all-abelian additive test and Nakayama.

## Alternative removing all of Halász and PNT

After my semiprime argument, the simplifier supplied a shorter
asymptotic Hilbert-space lemma in primary-scale.tex. I checked
that it suffices to control
$\sup_P\limsup_N\sum_{p\le P:\ u_N(p)\notin F_N}1/p$.
The fixed-prime pointwise limit of the quotient profile lies
in the bounded group off a fixed set of finite reciprocal sum.
The later residual discrepancy can be split into the **part
lying in** a fixed summable prime set and a part tending to
infinity. The latter needs no reciprocal-sum bound after the
new moving-prime lemma. For a moving character nontrivial on
the unstructured subgroup, take a further subsequence on which
its restriction to the bounded group is fixed and all its
prime phases converge. A nonzero twisted interval sum forces
finite prime distance of the limiting phase to a Dirichlet
twist. Its finite range on the complementary fixed primes then
forces the character to be structured, a contradiction.

For the varying Hilbert spaces in primary-scale.tex, Bessel on
any fixed prime set is uniform in the ambient Hilbert space
because the scalar Gram bound is uniform, and summing over
an orthonormal basis costs the norm squared of the tested vectors.
A common scalar threshold between two consecutive reciprocal
integers stays separated from the probability-vector entries
over every fixed compact log interval by a finite mesh. All
individual jumps are $o(1)$ there, so the finite superlevel
set remains unchanged. Its stabilizer has order at most
$1/\delta$. Along the final subsequence, convergence of subgroup
membership on the fixed orbit group and bounds at every fixed
cutoff give the asserted finite-value property. I checked this
both in the ordinary-interval reduction and the final fixed-field
application to the face obstruction.

The PNT comparison in primary-scale.tex also has an elementary
substitute. For arbitrarily small $\epsilon$ there is a fixed
$\delta>0$ such that after deleting any set of finite reciprocal
sum, one finds arbitrarily large pairs of primes with log gap
in $[\delta,\epsilon]$. Otherwise each unit log interval is
covered, on the remaining prime set, by $O(1/\epsilon)$ windows
of width $\delta$, whose reciprocal masses on $[j,j+1]$ are
$O(\delta\log(1/\delta)/j)$ by the elementary binomial bound.
This contradicts the Euler-product lower bound for small
$\delta$. The small nonzero shifts obtained simultaneously on
every finite list of log arguments generate a dense subgroup.
Composition of the approximating unitaries and continuity then
give the entire real line. The same gaps give uniqueness for
Archimedean exponents; ordinary Euler products give uniqueness
for finite characters and reciprocal divergence in $1\bmod4$.

The complete optional insertion is review-scales-elementary.tex.
For a reproducible integration test I ran review-inline.py
on a snapshot of /tmp/groupfree/scales.tex, combining these
elementary estimates with the direct §2 arguments. Three
pdflatex passes produced /tmp/review-citations/selfcontained.pdf
and .tex, 65 pages, with no warnings or undefined references
on the final pass. This reduces the analytic inputs beyond
elementary estimates to FH Theorem 1.1. The separate
multidimensional Szemerédi theorem remains an input in the
current §17. No edits were made to the public drafts.

The same elementary substitutions compile on the exact ba6b03c2
snapshot by running primary-root.py and then review-inline.py
on its output. The resulting 66-page file is available locally
as /tmp/review-citations/ba6.tex and .pdf with no compiler
warnings. The script keeps the references to Fr and FKM2 as
attributions and gives the arguments. It also inserts the
$d\ge3$ scope clarification.

Finally the shorter primary-sum.py argument also checks out.
Under the same target character list for both slots, compact
allowable-output lists have a closed sum constraint by projection
of a closed relation from a compact product. Each of the uniformly
boundedly many second-coordinate allowable values gives a single
first target. The Haar-translation bound for that target is
uniform, so independence gives exactly the required estimate
for equalities of sums without restricting the second image to
a prescribed finite set. This bypasses the separate additive test.

The same integration with primary-sum.py gives /tmp/review-citations/ba6sum.tex and .pdf, also 66 pages and clean after three passes.

The further primary-small-shifts.tex shortcut also works. The
prime-gap observation is uniform for deletions with any given
bounded reciprocal mass by the same binomial estimate. Taking a
fixed finite mesh and iterating a good gap at least $\delta$
therefore costs $O(h\tau/\delta)$ as claimed.
