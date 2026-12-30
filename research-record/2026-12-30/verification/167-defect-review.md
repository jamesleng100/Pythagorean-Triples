# Finite-defect module audit

Verification worker, 2026-12-30 11:10 UTC. I checked the argument in
squares-pole-defect.tex at blob 523dd325d0caf1324479b481125a2c774afa02e1
against the field argument reviewed in report 164. I found no gap
under the finite-centre and fixed-target assumptions as stated.

* For each fixed dilation, all correction factors in the modified
  power law come from finite lists of size bounded in the sample
  scale. At the generic sample the ultrafilter picks an index from
  each list. The scalar multiplier is therefore in the coefficient
  field even though list lengths can grow with the dilation. This
  does not affect any circuit estimate, the final monomial basis,
  or the disjoint exponent intervals for the numerator shifts.
* Since the central kernel is finite, finite defect in the quotient
  gives finite defect in the original group. Taking the indicated
  exponent of a lift of a divided argument gives a central map with
  finite corrections. After this replacement all external multipliers
  can be absorbed into fixed inputs by a finite union. Two dilations
  with an allowed ratio eliminate a moving target.
* Maximality of the smaller-ring annihilator gives primality by
  applying maximality to each nonzero scalar multiple. It also gives
  injectivity of scalar localization on the cyclic tuple. If a
  localized common multiple had tight translates, clear its common
  denominator and choose each target tuple from its attained values.
  Equality of two such translates descends by injectivity on the
  cyclic module. Project to a nonzero component to contradict the
  fixed-target hypothesis. This argument never requires injectivity
  on the entire module of entries.
* The scalar coordinates extend to every unit subgroup image on
  which the ground field acts faithfully, including an idempotent
  restriction. The bounded-error estimate is an ordinary geometric
  telescoping after repeated doubling. Within a given scalar coset
  the integral lattice and its finite torsion give the uniform list
  bound. These estimates justify both the fresh-prime contradiction
  and the final uniform union bound.
* The prime-to-characteristic algebra is a directed union of finite
  products of fields. After localization, every element of the larger
  algebra has a suitable characteristic power in the residue field.
  The unit-or-nilpotent dichotomy makes the latter algebra local and
  Nakayama applies to the finitely generated module. The tuple cannot
  vanish locally because any common annihilator would act as zero
  on the entire generated module.
* The real restriction is dropped after retaining only its uniform
  scalar-coordinate bound. The residue model concerns the classes
  modulo the scalar subgroup, whose joint distributions and branch
  data converge by fixed finite truncations. It needs no independence
  assumption on the actual lifts of those classes. For all used lower
  orders the excluded sets ensure integral scalar coordinates at the
  selected primes. Adjusting by a scalar and then by torsion gives
  primitive roots with zero scalar coordinates, because the first-order
  coset is nontrivial. The variable representatives after removal of
  those roots are confined to uniformly bounded lists determined before
  exposing any selected digits. The Laurent-polynomial bound is then
  uniform over leaves, with the cutoff chosen after the real restriction.

