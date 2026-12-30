# Final integration check and scope

30 December 2026, 20:34 UTC.

## Finite colours

I checked the 48-page assembly `exploration/simplification-dec30/partition-simple.tex`
with SHA-256 `4b09a272e57f93935b0d83fa86319059595d666378b0ee85421e1dfced939adf`.
The compiled source in the temporary directory has the same digest.
Its log has no undefined references, warnings or overfull boxes.

The revised two-block proof states which variables are retained in
each conditional expectation, as requested in the earlier review.
The shortened fixed-atom lemma now concerns only integers in an interval.
Both uses of this lemma are explicitly on such intervals. Passing to a
subsequence on the countable image gives a subgroup because closure
under the group law is a finite membership test at each pair. The
cardinality bound and Fatou's inequality give the finite-value conclusion.
The removed ratio-atom assertion is unnecessary. The shortened bounded
quotient lemma follows from the new atom lemma and the density of the
logarithms of the high-prime subgroup. The finite conditional law follows
directly from the compact rotation law.

I checked that the transport definitions and the connected-family theorem
retain their hypotheses, that the characteristic factor assertion is only
for position 2, and that this suffices for the single-reference-point
argument. In particular the reference event implies closeness of the
projected colour probabilities at 2 and 3 in conditional mean. The
unchanged single-slot law at 3 then gives a positive lower bound for
the projected indicator at 2 times the original indicator at 3.
This avoids any need for a projection at 1 or 3.
At the end, \(D_j\le\epsilon_j^{-1/4}\) gives
\(D_j^2\epsilon_j\le\sqrt{\epsilon_j}\) when the mean is nonzero.
The same \(M_j\) therefore works for every fixed grid in the iterated
limits. The zero-mean case is immediate. The final compactness argument
uses only a left-invariant probability on the closed orbit space.

I found no substantive gap in this integration pass. The earlier
review of the new arithmetic is in note 363. Notes 360–362 cover
the related common arguments in the companion manuscript, among
them the proof via fields of positive characteristic. The statements
remain research claims subject to external mathematical review.

## Square-density manuscript

The final check of the assembled version reached the local functional
equation before work was redirected to finishing the finite-colour
paper. I checked the following interfaces, complementing notes 353–362.

* I compared the prime-block and finite-quotient clarifications in
  the revision with SHA-256
  `60e184860d61fe391dc67bdabc2f6aae83b950ac5ca21fad4b0630899d1c223c`.
  They resolve the two earlier presentation issues. The finite group
  bound uses the product of any finite set of localizations with the
  original solution probability. The determinant construction picks
  fixed precision before the order of the residue root is compared
  to it. It requires the six signed exponents to be distinct modulo
  that precision. This works also in characteristic two.
* In the countable-group argument an actual equation with a torsion
  entry reduces to the prime case. For a torsion sum of admissible
  labels it is important to compare two second ratios with the same
  valuations at the order's prime divisors. The reduced denominator
  acts invertibly on that torsion sum. This justifies the passage
  from rationalized equalities to the contradiction on actual
  vectors. Divisibility at a high prime follows by comparing with
  one fixed occurrence and then applying the inverse of the varying
  group element. The ordinary alignment conclusion follows after
  restricting low coordinates to compact windows up to small loss.
* The polynomial torsion test uses only fixed-precision congruences
  before taking the lattice limit. In a nonsingleton first-light
  interval all other final prefixes of that interval are heavy.
  In an isolated level their parents are heavy, with at most \(p\)
  children each. Conditional on all other samples and the slope,
  successful prefixes are nested. Therefore one sums the light-mass
  bound once per slot. The independent long exponents in the
  concluding corollary are tested only after the inner precision
  is sufficient for the orders in both fixed blocks.
* Componentwise graph estimates use a countable globally measurable
  dense list, then fixed marginal bounds. The old structured
  projection survives the ordering extension. The stabilizer of
  the finite conditional set is trivial on an invariant set of
  full measure because injectivity of the first coefficient on
  torsion excludes nontrivial stabilizers on a positive set.
  A base-measurable combination needs just the finitely many
  records used in its finite conditional supports. This is enough
  for the increasing join assertion.
* The potential step averages a measurable lower bound, so the new
  factors need only be chosen separately at a typical component.
  The old low lift projects along countable fibres with counting
  measure, preserving the required list of conull identities. For
  the invariant-row argument the second application of the tensor
  comparison keeps the high coordinate fixed in both tensors.
  The positive partial trace supplies a nonzero compact section.
  In the path argument, use fresh samples on repeated edges and
  a shared auxiliary row for the triangle of differences. The
  bounded defect then has a well-defined average, irrespective
  of the integrability of the uncentered displacements.

The last sections were checked in their earlier individual sources
in notes 357–359. I did not complete a separate second pass of those
last sections in the assembled file before the stop request.

## Record of materials

All my mathematical notes and contributed sections are in this
directory. The numbered temporary TeX test directories contain
concatenations of numbered sections with manuscript snapshots at the
time of testing, plus TeX build products. Some of those snapshots
predate subsequent revisions of the same drafts. The remaining
temporary files are compiler logs and a copy of the companion source
with digest beginning ce7c6137, identified in notes 360–362.
There are no independent mathematical notes outstanding in those
temporary files.
