# Review of rational mixing

Verification worker, 2026-12-30 11:08 UTC. Source blob
2f332c0c201a543969812375a88fc0f41d20e8d0. I checked the seven
sections of the draft, the operator hypotheses against the proof in
sections/crossing.tex, and the application of the scalar and module
estimates reviewed in report 164. I found no mathematical gap in these
steps. The following checks describe where the hypotheses matter.

## The tower in Proposition 3.1

* For a product over any joining of the bases, conditionally independent
  fibre laws let one expand the distinguished function into terms
  centred in at least one coordinate. In an admissible extension that
  coordinate still has its prescribed law given the new base and all
  the other fibre states. Bounded multipliers from these other
  coordinates can be absorbed at the distinguished time. This requires
  the quantifier over all admissible extensions in the definition.
* If $Z|V$ witnesses a generator on $Y|U$ and $Y'$ is over $Y$, then
  $V$ is independent of $Y'$ given $U$ in $Z\times_Y Y'$. Thus the
  base $V\vee U'$ is admissible even when the new $U'$ has no
  independence from the old $Y$ given $U$. Testing on $Y'$ reduces
  exactly to conditional expectation onto $Y$. This proves the
  monotonicity needed for later base enlargements.
* A single orthogonality statement for generators alone would be
  insufficient. For a product already represented as the projection
  of an $A$-measurable variable $a$, the new fibre product gives
  independence of $V$ and $W$ given $U$. Since $U\subset A$,
  the factor $D=A\vee V$ still gives the prescribed law on $X$.
  The joint law of the sampled positions and translated marks then
  retains that law for $x_i$ given the entire other positions and
  all mark and $D$ data. In testing this, every finite cylinder in
  the last two fields is a bounded weight on the initial $D$ for
  each fixed sample. The $L^1$ condition on the original extension
  applies before passage to the limit. Conditional independence over
  $Y$ gives the translated old projection times the new generator
  in the required position. This proves the product induction.
* Taking the join at an ordinal limit preserves the conditional law
  by martingale convergence. Stationarity occurs at a countable
  ordinal by separability. If no earlier stage stabilized, the
  successive strict inclusions would give uncountably many mutually
  orthogonal nonzero differences. This also checks idempotence of the
  tower used in the three-copy argument.

## Sating and the operator square

The extension category in the proof fixes the law of the starting
state given each object's base. A morphism need not preserve the full
conditional law of an intermediate state. The preceding monotonicity
is strong enough for exactly these morphisms. The list of maps to
the starting base is essential when making several projections.
One can present a common object with different distinguished maps to
the starting state, one at a time. Including marks through all the
listed maps in each presentation gives the same underlying joint
law and fields, so both sated conclusions hold there. The countable
inverse-limit construction preserves the starting law, and finite
coordinate and mark tests are dense in the limiting joining.
Tests pulled from old stages retain their old laws. The usual
monotone energy comparison therefore works even when the tower of
the limit is larger than the join of old towers.

Given the bare base and mark data, proper subsets of states have
product law by the shorter-order hypothesis. Applying the product
property and the tower to each proper subset preserves this assertion.
For a row in the square, enlarge the column base by the chosen other
rows. The projection is admissible because at most $k-1$ rows are
involved at this stage. The new joining tower contains $E$ and all
the chosen other rows by monotonicity. Its join with the column state
field also contains the specified whole columns. Conditioning down
uses that the row parameter and its own entries from those columns
are among the displayed data. This gives the indicated row kernels
and their products for proper groups. Bayes disintegration now gives
the required column independence given a whole grouped row. Together
these facts verify all three hypotheses of the crossing proposition,
including the conditional law for an off-row cell.

Satedness for a singleton state omitting all marks gives the separate
one-cell assertion. The column parameter given the shared state uses
only its base coordinate by the single-state marginal, hence the two
parameters are independent given this base coordinate. Consequently
the projection-intersection conclusions apply to two independent
draws at a fixed base point, also to a procedure paired with itself.
The positive operator formed by averaging the projections has kernel
orthogonal to almost every range. A vector in one such range
orthogonal to its exact lines is killed by almost every independent
projection and must vanish. Countability then follows from the
closed identical-or-orthogonal property in the separable rank-one
projection space. For a fixed singleton, all groupings give the same
active space and the common orthogonal list therefore gives the
same exact lines. Factoring off each partner in turn is legitimate
since all other $k-1$ states have product law. The product bound
for the expansion follows by Cauchy--Schwarz on one state versus
the other $k-1$ states.

## Actual equations and hidden partners

The new marked procedure in Section 5 uses the current base. Keep
the old lists as well. Forgetting the new list makes the new object
an extension in the original category. Satedness for the old
parameter retains the old row laws and matches. Satedness for
one slot retains the conditional occurrence probabilities of the
old lines over the enlarged base, because the old parameter given
that state only uses the old base coordinate. The square thus
provides a positive event with one old column match and the new
row match. Intertwining the column projections along an edge
propagates membership to every partner. Pulling these phases back
at finite samples puts their product inside one fixed exact group.
Its integral is zero or has modulus one. This contradicts the
choice of the mark on the interior of the unit disc.

In the two-copy extension over $X$ the sharing of $x$ does allow
dependence inside a column. It preserves both single marginals
given $U_1,U_2$, and the tower preserves both again. Given the
enlarged parameter and the second row, the proper columns are
independent with their conditional pair laws. The argument uses
satedness at the second projection for the parameter joined with
the proper state field. For any first-row phase match, projecting
onto these columns gives norms $a_i=\prod_{j\ne i}a_j$. Visibility
forces one norm positive by the common $x$. All norms are then
one since $k\ge3$. The equality case of conditional expectation
therefore identifies the phases up to scalar across each column.
This proves the transfer of the hidden partners using only one
visible line.

On three copies the factor $V_{ij}\vee U_k$ is between the starting
three-base field and its stationary tower. Idempotence and
monotonicity give the same tower from either starting field.
The extra $u_k$ has a law depending only on $b$ even given the
first pair of states, so Proposition 3.1 applies to the full pair
law. The two successive pair parameters are independent given
$y_2$, and each conditional law depends only on $u_2$. Hence
they are independent given $u_2$. The two partners selected from
a transferable line in copy one agree up to scalar under the
third pair law. Independence shows that the selected line in
copy two transfers almost surely to a third copy. Symmetry and
uniqueness give the stated bijections and cocycle.

## Counting and arithmetic

The triple law proves idempotence of the transition on the countable
bundle since sampling the second pair conditionally on the first
reduces to sampling given $u_2$. This operator preserves counting
over the base by the bijections. Its positive square-summable fixed
function makes each nonempty common level finite. The common level
multisets are deterministic over $b$ by conditional independence of
the two $u$'s. Recording absolute means of all words records exactly
the constant words and their variances. Transfer preserves these data
by the two marginals and multiplication of phases up to scalar.
The compact permutation choices give the claimed group and ambiguity.
Conditional pair correlations for centred word representatives
exclude every nonzero transported match after cutting off the orbit
size and the variance. The surviving full match produces actual
constant products by Section 5 and descends to a zero word over $B$.
The nonzero words are ensured by nonconstant exact lines.

Finally, over a point the spectral condition gives the pair estimate
by convolution, including rational functions of higher pole order
since their exceptional subgroups lie in $E_1$. Compactness lifts
the countable rational group action by solving each finite subsystem
on a cyclic subgroup. Pair escape at $t,0$ excludes nonzero
exceptional vectors by the tightness lemma. Passing to fixed
representatives from finite compact orbits then gives precisely the
module contradiction. This application uses no unproved converse
from a scalar exceptional criterion to the existence of an exact
nonlinear relation.

