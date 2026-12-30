# Relative simple-pole mixing audit

Verification worker, 2026-12-30 11:23 UTC. I checked the sibling's
squares-pole-centres, squares-pole-relative, squares-pole-marks and
squares-pole-closure TeX files at blobs
e6f89e722a08e1297de7cb724f652966776d6adc,
7f8c45aea4dc1534d243747c9e8bd197e7cfe45f,
a5a940af3ca8abff908e891d9108ad2660c61057 and
9cb3da0b34f95d64733040cdee4a628df6ab5837.
The earlier inputs are reviewed in reports 164, 166, 167 and 168.
I found no further mathematical gap.

## Centre correction

The argument of [N] on relative positions uses only closure under
inverse laws, support from a nonzero multiplier, and uniform
tightness on the supported subspace. These are available in the
additive setting. For the tensor comparison in [N] the limiting
multiplier is continuous at the identity in the new metric, and its
real part close to one forces closeness in that metric. The
trigonometric approximation and the resulting compact tail argument
apply without change. Strong convergence of the twisted operators at
fixed times follows by dominated convergence. The cost used for a
Borel minimizing choice is lower semicontinuous since all the laws
are finitely supported. The initial subgroup with central finitely
generated commutator has a finite-rank image for the approximating
map. Pairing with finitely many rational basis elements gives bounded
integer coordinates on $H\cap[0,1)$ by homogenization. The kernel of
these coordinates has finite commutator and captures the centres up
to tight cosets. The second application of the spectral argument
uses only this sufficiency hypothesis. For the atom test the
stabilizer of the finite orbit is taken in the abelian quotient,
and tightness on its orbit quotient suffices since the original
orbits over those values are finite.

## Types and occurrences

The single reference time controls all pair averages because
$f\otimes\bar f$ has no $E_1$ component on the relative square.
A nonzero component would have sampled translates in a finite
list up to small average error. This contradicts the absolute
correlation estimates obtained from the assumed pair test.
Marking the actual constant products and then sating again makes
them exact in the new procedure on the marked event. This step
requires only the smaller-order property of the new starting object.

For each pair of columns, satedness for the two shared states
makes their conditional joint distribution given the row parameter
depend on the two base points in exactly the asserted way. The two
$Z$-coordinates have full conditional marginals since the pair
operator commutes with the projection to each $A$-coordinate.
Conditional independence over these coordinates and equality of
the two membership indicators force them to take deterministic
values. Varying the singleton column position yields positivity
at all slots. The two full marginals imply uniqueness of the
partner type. Conditional independence of the two $U$-points over
their $A$-points then puts every occurring type in the atom lists.

The augmentation by the local increment uses a conditional
distribution determined by the two $A$-points, common to every
choice of the coordinate map $a_i$. The second $U$-point and the
increment have the product law before conditioning on a match.
This is enough to give positive probability of a successful
shift from each occurring type. Composition of three partial
shifts and absolute continuity give the full spectral support
claim, since pullback has the whole space of the domain as range.
The weighted squared-distance argument uses domination twice,
first by the unweighted distance measure and then by the marked
pair law, so no continuity of the type map on the limiting
coupling is assumed.

## Marks and ideals

The identification of the $E_1$ factor on the counting extension
uses scalar cancellation with all $E_1$ twists. The local action
on type functions follows by strong approximation on relative
products, using finite-support tests and then truncation of the
integrable base weights. Conditioning on an active type indicator
leaves both individual state marginals unchanged. The second
class is present with positive conditional probability by the
atom definition. This forces the partner indicator to equal one
on the same event. Thus the empty classes are respected too.
A class is simultaneously exact at a positive occurrence, so
each nonzero word is an occurring centred line.

The maximal identity-support argument of [N] applies to these
absolutely continuous marked couplings. Three increments have
absolutely continuous sum and the reference shifts are ergodic.
The countable class extension carries the reference eigenfunction
criterion and therefore collapses to the whole spectral factor.
Each edge of the bridge has the conditional product law after
sampling internal points independently, including the first and
last edges because each has an independently drawn internal endpoint.
The actual paths have at least two edges. Domination needs only the
individual increment marginals, not joint domination of the path.
The free group of marks commutes with actual time transport by the
displayed conjugation law.

The ideal criterion works with the forward and reverse local
measures. Successful steps almost surely land on reverse-active
atoms by preservation of counting over the base. This supplies
the alternating paths of length three. On the normalizer quotient
the point stabilizer is shared by every generator with that ideal.
The corrected labels have the common ideal $I\sigma$, and a first
choice of $g$ restoring $I$ makes $g\sigma^{-1}$ normalize $I$.
The finite conditional mass cutoffs in the disintegration over
ideals ensure that products of the truncation sets have finite
integrated measure. This licenses the application of the centre
criterion on almost every quotient fibre. The word truncation
requires only absolute continuity of the separate generator
marginals and bounded length after truncation.

## Final contradiction

A pointwise atom would give pointwise tightness and hence finite
lists with uniform success probability on a set of positive finite
measure. Applying the corrected maps to the whole lists, then
truncating indices, gives a transported line equality at fixed
indices on positive mass. The input law on $U$ is absolutely
continuous, so the pair estimate rules this out. The same index
truncation after applying a fixed group-ring multiplier to the
actual equations gives the shorter-order contradiction whenever
some but not all entries vanish. The resulting Hamming distances
are small by dominated summation. After exact ideal alignment,
the section graph measures are dominated separately at every
sample. This allows tightness of each corrected input. At the
anchor the time $d_k=0$ may simply be added as a single deterministic
law to the tight family. The fibrewise finite-list estimate using
the squarefree theorem now applies on a fixed finite-measure domain
and dominated convergence gives the desired contradiction.

