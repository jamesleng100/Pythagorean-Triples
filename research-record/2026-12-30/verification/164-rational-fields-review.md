# Scalar and module audit

Verification worker, 2026-12-30 10:58 UTC. I reviewed the four sections of
the standalone rational-fields TeX draft at blob
e452901d7317a492263bab316ca171b0cac69f64 and the pole-modules section
at blob 131c84ed1f9507d9224d46ed4d3846c6a191daa6. I found no mathematical
gap in the statements as written.

## Face argument

* Diffuseness handles one variable since a bounded-degree nonzero
  univariate polynomial has boundedly many roots even in positive
  characteristic. Minimality is across subsequences and all fixed
  bounds. Freezing an absent face variable absorbs its value by
  translation in a remaining coordinate and reduces dimension.
* At the probe stage there are $s_i+1$ outputs algebraic over
  $s_i$ values and the other lists. Over the field of those other
  lists and coefficients one output lies in the algebraic closure
  of the others. Fix the index and a finite polynomial witness
  after clearing denominators. The off-diagonal shifts
  $(x_i+u_j,z+u_k-u_j)$ ensure that recentering this index preserves
  both membership conditions, with earlier parameters fixed.
  This stage precedes the choice of the dilation set, so all bounds
  from its finite witnesses are uniform in that choice.
* The smooth-part decomposition in the common-dilation lemma gives a
  bound on the sum of the rough reciprocal weights uniform in $T$,
  after fixing the exponent cutoff $L$. The density on the final array
  may depend on the finite dilation set. Its dyadic proportion and the
  degree bounds do not. All generic samples used with countable
  families of shifts are consistent by the finite intersection property.
  For the joint family the factor $\prod d$ makes the compensating shift
  of $T$ integral. The shifts in $(t_j,h_i)$ need not be small uniformly
  over the countable list.
* In the independence proof for $Y_{d,v}$, freeze $X,T,\mathbf a$
  and all but the test $t_j$. Each $x'_i$ varies with $h_i$ alone,
  and $z'$ varies with $t_j$ alone. This is an injective map in the
  unfrozen variables, with density losses bounded for the fixed indices.
  Each field-generator function missing one $h_i$ gives a legitimate
  other-face function, and each remaining output is a first-face
  function. A relation would shorten the first face. No uniform degree
  bound on this hypothetical relation is needed here.
* For the addition of indices along $i$, the probe at $a$ leads to
  $Y(X(t'),z+a-x_i)$ by equality of sums. This input is licensed by the
  second membership condition at $(X(t'),z+t',\mathbf a)$, since
  $(z+t')+a-(x_i+t')=z+a-x_i$. This last argument is independent of all
  $h_k$. At the original shifted probe the retained lists $G_k$ for
  $k\ne i$ still miss $h_k$, and $F$ at the probe misses $h_i$.
  Thus the composition introduces only a bounded number of intermediate
  values at fixed degree. Resultant elimination, including truncation
  at the actual degree, works over the coefficient field by factoring
  over its algebraic closure. The lowest nonzero coefficient in the
  auxiliary variable retains every nonzero specialised factor.
* The filtration bound follows from the domain property of the previous
  algebra. Reversal follows by counting the monomials in $r+1$
  elements against that uniform growth bound. The circuit to one
  dilation uses $O(\log D)$ adjunctions of uniformly bounded degree.
  The field $K(V_d)$ has degree $d^{er}$ over $K(Z)$ also for
  inseparable powers by the distinct monomial remainders. Large primes
  must therefore all enter at the first circuit. The log-product lower
  bound contradicts its polynomial degree bound.
* The homogeneous lift of $(X,Y)$ to $w$ has full positive density
  after adjoining the independent kernel directions. Shifting in the
  fixed numerator direction leaves $Y$ unchanged. Every nonselected
  pole denominator after shifting still ignores its designated block,
  and each numerator monomial misses at least one of that block.
  Corresponding characters belong to the face field. In the selected
  pole the leading exponent is $a d^j$. The less rapidly growing
  exponents use a fixed finite list of characters and their inverses.
  Clearing a common matrix denominator gives disjoint exponent
  intervals in the transcendence-basis element for all sufficiently
  large fixed $d$, independently of characteristic. The no-proper-subsum
  condition holds on all tested shifts simultaneously.
* The final freezing uses averaged collision bounds for every fixed
  box. Outside the fixed bad primes, any element of the kernel with
  valuation at most $-j$ would imply $A/p^j$ is in the kernel by
  integer multiplication and Bézout. The collision exclusions therefore
  have divergent reciprocal cost by activity. Markov and diagonalisation
  are compatible with a fixed positive fraction of good fibres. The
  converse uses finitely many exceptional local data after discarding
  a summable tail, which yields convergence in total variation on
  the countable image.

## Module argument

* Localization away from all $T_d-1$ works under injectivity on the
  common cyclic tuple. The module of entries remains nonzero and
  finitely generated. A maximal ideal containing its annihilator
  gives nonzero localization and nonzero residue by Nakayama.
* Passing to a common torsion multiple, then prime order if available,
  preserves the tested equations. In the rational case denominators
  clear inside the torsion-free cyclic module. The prime-to-characteristic
  ring is a union of finite products of fields, hence regular. Every
  prime in the tuple support preserves a nonzero localized tuple.
  The primary augmentation ideal is locally nilpotent on finite pieces
  and is the unique maximal ideal of the resulting group ring.
  Nakayama uses only finite generation of the module of entries,
  including when the prime-primary group is infinite.
* The idempotent of any nonempty clopen subset lifts to a multiplier
  nonzero on the tuple. Reducedness of the quotient proves the fresh
  prime divergence on that clopen subset. No simultaneous nonsparse
  character at all orders is required.
* For each fixed leaf, lower-order values are approximable by finitely
  many residue data. The scalar estimate applies to each fixed list
  yielding a nonzero class coefficient, then the approximation error
  tends to zero. Only finitely many leaves and scalar characters are
  used for fixed error tolerance. The argument therefore needs no
  uniform estimates across residue fields.
* Success at a selected prime constrains just its denominator valuation
  and numerator unit condition. Earlier failures and subsequent choices
  concern other primes. Conditional on the path the selected unit ratios
  are independent Haar units. Varying digit $a-1$ isolates the coefficients
  of order $a$ by a Laurent polynomial of bounded width on distinct
  points, since $p>J$, the unit is nonzero modulo $p$, and the primitive
  $p$-th root lies in characteristic different from $p$. After removal
  of the common factor in each child group the smaller sums ignore
  this digit. This licenses the unconditional union bound without
  conditioning later tests on earlier vanishings.

## A limitation of the module statement

A simple example illustrates the role of the entire cyclic module.
Let $M$ be the additive group of $\prod_p\mathbb C$ and let $T_q$
multiply coordinate $p$ by $\exp(2\pi i\{q\}_p)$, where $\{q\}_p$
is the rational $p$-adic fractional part. Restrict $M$ to the countable
submodule generated by the vector $w=(1)_p$. The vector $w$ is
nonexceptional since $T_{d/p}w\ne w$ for every $p\nmid d$. Yet
\[
             (T_h-1)(T_{1/h}-1)w=0 \qquad (h\in\mathbb Q^\times).
\]
Indeed one of $h,1/h$ is integral at each prime. Expanding gives four
pairwise nonconstant differences of simple-pole functions and a
relation for every slope. All four coefficients are nonexceptional.
The common cyclic module contains nonzero exceptional tuples since
$(T_{1/p}-1)w$ is supported at $p$. This explains why excluding
exceptionality only on individual coefficients would fail.


## Compact ambiguity and moving targets

The sibling's squares-pole-compact TeX note gives the analogous
four-term example in characteristic two and a two-term unipotent
example. I also checked its two assertions. Every finite subsystem
of lift equations is solvable on a cyclic subgroup of the rationals.
Compactness of the product of cosets gives a genuine lift. The
collision test at the bad primes applies to every nonconstant
rational function in the question. The tightness converse uses
simple poles throughout. The finite size of each compact orbit and
normality allow arbitrary fresh choices of lifts. In the moving-target
argument the selected primes have reciprocal sum as large as needed
relative to the putative positive density. Chebyshev yields more than
twice the number of possible base pairs $(v,n)$, after which two
fixed distinct prime shifts work on a positive density along a further
subsequence. A nonconstant Laurent coefficient excludes all but
finitely many collision ratios in the doubled list. I found no gap.

