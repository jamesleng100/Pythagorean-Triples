# Verification of the local snapshots at 12:26–12:46 UTC

## The stricter square-progression estimate

Reviewed squares/fifths.tex SHA-256 56b644e6 and scripts
square_fifths.py 404d683c, square_fifths.txt 6416e141,
square_fifths_stability.txt 31f8998d, square_cover.cpp f24634cb,
square_cover.txt 835732fb.

Both distributed certificate programs pass. The C++ program also
passes an independent build with extra warnings. Its search closes
after 18967 nodes. The ten unordered pairs of residues modulo five
form two translation classes, represented by masks 3 and 5. Thus
the first branch reduction is valid. Local elimination never
removes an extendible value, since at every repeated occurrence
of a base the enumerated triples require the same proposed mask.
The program computes the true valuations and integer bases by
successively substituting a factor 25 for a factor 31. In this
file only heights zero and one arise.

I also used three independent checks in /tmp. They all pass.

* review-fifths-138.py constructs permutation actions by explicit
  cycles and the complete table of ratios from all 24 permutations
  of the row entries. It compares primitive integral tuples up to
  sorting, evaluates the Boolean edits before symmetrizing over
  eight permutations, and runs all $2^9$ and $2^{11}$ assignments.
  This recovers 65 and 11 edits, cost 1681480 and minimum corner
  penalty 1448160 in the original certificate. It recovers 62
  and 12 edits, cost 127688 and minimum corner penalty 102688 in
  the new one. Here $B_0$ ranges from $-3064$ to 62248 and is
  zero on 33 patterns. This confirms that a pointwise positivity
  argument would not work for the second certificate.

* On each of the 2048 strips the independent script reads the
  outer rows and the inner window first, the labels of each of
  the 256 states last. I computed the entire distance matrix
  by Floyd–Warshall rather than running the program's relaxation
  loop. The raw costs reach $-4088$ but the minimum diagonal
  (shortest nonempty directed cycle) is zero. Shortest distances
  from one state give an alternative valid potential. The
  identity $\mathbb E\phi(u)=\mathbb E\phi(v)$ follows by
  simultaneous multiplication by $r$, valid without independence
  of any bits.
* review-cover-mod138.py encodes actual bits at positive rational
  arguments up to multiplication by powers of $r^5$, using
  exact fractions rather than the C++ valuations. Requiring
  exactly three visits in each of 103 windows and avoidance in
  every translate gives 515 variables and 2235 clauses. Z3
  returned UNSAT. More strongly review-cover-raw138.py keeps all
  527 separate rational positions with no periodic identification.
  It requires at least three visits in each of the 115 distinct
  unrolled five-position windows. Every triple translated by
  $r^j$ for $0\le j<5$ is forbidden. Z3 returned UNSAT on these
  1840 clauses as well. Allowing a single bad window instead
  gives SAT, so the pointwise union estimate cannot simply
  be replaced by requiring two failures throughout.

For $h_b=1$ the four common locations retain exactly the same
missing residues. At the two endpoints the only possible extra
missing residue is the same one. Thus the union of missing residues
of the two windows has size at most two, without requiring equal
cardinality. With the sign convention in the text, $-j$ for $nr^j$
comes from $-(j+t)$ for $br^{j+t}$ by adding $t$. The direction
of the shift matches the C++ program.

The arithmetic is exact. The second score error is
$(8\cdot127688+4\cdot102688)/(8\cdot18432)=22379/2304$.
The window factor is $8\cdot18432/1024=144$, the union
factor $115\cdot144=16560$, and the row contribution after
division is $690/16560=1/24=96/2304$. This yields $22475/2304$
and threshold $3/5-1/82800$ as stated. For the introductory
sentence about high probability of exactly three visits one
can optionally add
$\mathbb P(C>3)\le5a-3+3\mathbb P(C<3)$ by expectation.
The proof of the strict bound uses only the lower-tail inequality.

The C++ verifier also passes with undefined-behaviour and bounds
sanitizers enabled. Three isolated pdflatex passes built squares.pdf
in 62 pages without warnings and finite-colours.tex ba6b03c2 in
66 pages with just an underfull hbox at lines 2437–2449. The latter
is the same snapshot as in review-citations.md. Its arithmetic and
external interfaces were also checked in review-frob.md,
review-rootdefect.md and the cited dependency audit.

## Updated finite-colour proof

I rechecked the actual subsequent snapshot 66778d03. It differs
from /tmp/groupfree/inline-small.tex in two introductory
clarifications only. Its first pass comparison against ba6b03c2
confirms that all substantive changes are the versions I checked
in review-citations.md, including the shortened transfer by a
fixed log mesh and the unrestricted sum bound for defects.
Three isolated passes build 66 pages, with just one underfull
box at lines 2533–2545.

I checked its proof order afresh. The short-interval variance
test for the pretentious factor uses only the elementary
concentration lemma on the grid $Q=M!$, $a=b=1$. The scalar
aperiodicity deduction uses only the Hilbert Bessel estimate,
fixed bounded-gap observation with $\delta(\epsilon)>0$, and
diagonal extraction. The Gaussian Kátai argument uses only
linear-forms replacement for eight pairwise nonproportional
forms, on polygons and fixed residue conditions. The distinctness
of directions follows from the two rotations at distinct odd
prime norms and is independent of the arithmetic rigidity
theorem in which it is proved. The replacement lemma uses
only Frantzikinakis–Host and elementary Fourier and
Cauchy–Schwarz estimates as detailed in review-citations.md.
Aperiodicity for one test is uniform on subintervals of
$[CN]$ with fixed residues by the usual finite mesh. The
new exposition avoids circular use of any weighted conclusion.

The only deep external analytic input needed uniformly in a growing
family of multiplicative functions is the Frantzikinakis–Host
decomposition. The pointwise limiting phases in the finite
profile argument use a fixed finite list of Dirichlet twists at
a time and diagonal extraction over all of them. For the unit
characters at the residual primes, all conductors modulo the
prime are handled uniformly by Gauss sums on fixed progressions.
The passing fixed-cutoff atom bound is exactly the one needed
to ensure that the stabilized exceptional prime set has finite
reciprocal sum. The remaining moving primes are handled by the
zero-exponent characterization and residue replacement.

The profile proof at lines 3012–3079, the two successive reductions
to the least submodule at lines 3346–3418, and the final fixed
characteristic scalar implication at lines 4530ff retain all
the hypotheses of these shortened estimates. I found no
unsupported interface introduced by the latest edits.

