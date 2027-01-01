# Removing logarithmic drift in the one-scale argument

The target is [OneScale](Pythagorean/BandNormalize.lean), the remaining additive input after [annulus extraction](Pythagorean/BandAnnulus.lean). The proof is being built under [cyclic structure](Pythagorean/CubeStructure.lean). Consult [work-log.md](work-log.md) for which steps have passed Lean.

## A common frequency map

Let $\Gamma$ be the group of all characters of the positive rationals. Let $B$ be the subgroup consisting of those $\chi$ such that the primes with $|\chi(p)-1|\ge\epsilon$ have finite reciprocal sum, for every $\epsilon>0$. The scalar argument of [SignalConstant](Pythagorean/SignalConstant.lean) implies
$$
  (q\mapsto q^{it})\in B \quad\Longrightarrow\quad t=0.
$$
Indeed divide $x\mapsto e^{itx}$ by $1+|t|$ and apply the constancy criterion. Consequently $\mathbb R$ embeds in $\Gamma/B$. Divisibility extends the inverse to an additive map on the quotient. Write $A:\Gamma\to\mathbb R$ for its pullback. No continuity is required of $A$.

The limiting mean of a moving phase, on logarithmically rescaled intervals, is either zero or a constant times $e^{itx}$. Lift the circle-valued homomorphism through the exponential covering. Uniqueness makes the lift additive. By [SignalBessel](Pythagorean/SignalBessel.lean), the limiting prime phase divided by $q^{it}$ belongs to $B$. Thus $t$ equals its image under $A$. All finite twists have zero image. Apply this argument directly to the phase corrected by the power with the prescribed exponent. Each residue class then has a mean independent of the endpoints after normalization by length. The expansion in [SignalResidue](Pythagorean/SignalResidue.lean) works for nonunit classes too.

## From a residue class to the box

Keep a congruence class and a rectangle on the box. The [bounded pivot](Pythagorean/CubeRemain.lean) leaves only a bounded number of strip intersections. On a horizontal slice, a form with first coefficient $a\ne 0$ has values forming intervals on each residue class modulo $|a|H$, where $H$ is a common multiple of all the strip and coordinate moduli. The centred prefix bound applies on all these pieces. This permits replacement by a periodic table, uniformly over the other multiplicative phases.

Expand this table into plane residues and replace the next phase at a finer modulus. For the last step, all that remains is to compare lattice counts in two residue classes. A fixed translation costs only $O(N)$, uniformly in the rectangle. This should prove independence of the corrected phase tuple from continuous tests of the two scaled coordinates.

## Use in the annulus

Split the finite-defect map into an additive part and bounded coordinates of integral defect. Include the integer parts of all the coefficients in the first coordinate before reducing modulo one. The map $A$ makes the drift corrections compatible with all the integer combinations of those coordinates. Only three pair differences of the four entries are needed.

On the chosen annulus the real lifts of these differences are bounded after drift correction and away from the eight boundary strips. Every limiting torus value has only countably many lifts. For each lift the remaining equation is analytic in the slope of one rotated vector. A nonzero logarithmic coefficient gives a singularity at a root of one of the distinct affine forms. With zero logarithmic coefficient use linear independence of the two squared slopes and the constant. An atomless slope law and independence then exclude positive mass on this event.

