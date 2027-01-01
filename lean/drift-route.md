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

Expand this table into plane residues and replace the next phase at a finer modulus. For the last step, all that remains is to compare lattice counts in two residue classes. A fixed translation costs only $O(N)$, uniformly in the rectangle. [DriftFactor](Pythagorean/DriftFactor.lean) gives the rectangle comparison for products of phases. [DriftApprox](Pythagorean/DriftApprox.lean) extends it to continuous tests of a torus tuple by uniform approximation with trigonometric polynomials.

## Use in the annulus

Split the finite-defect map into an additive part and bounded coordinates of integral defect. Include the integer parts of all the coefficients in the first coordinate before reducing modulo one. The map $A$ makes the drift corrections compatible with all the integer combinations of those coordinates. Only three pair differences of the four entries are needed.

The implementation takes differences from the fourth entry. In the interior the first spatial coordinate is positive. Write the ray as $(1,r)$ and a rotated ray as $(X,Y)=(a-br,b+ar)$. For each rotation the interval of allowed rays is given by $0<Y<X$, and the interior strips confine the rays to a compact subset. The common factor of the two spatial coordinates disappears in the differences of the logarithms.

## Finitely many exceptional rays

A single row with fixed real offsets $c,d$ and logarithmic coefficient $\beta$ is
$$
 s\big(c+\beta\log(XY)\big)+(1-s)\big(d+\beta\log(X^2-Y^2)\big),
 \qquad s=\left(\frac{2XY}{X^2+Y^2}\right)^2.
$$
[DriftZeros](Pythagorean/DriftZeros.lean) treats two such rows with the same $\beta$. Infinitely many coincidences on the compact subset imply an analytic identity. At the larger of the two lower endpoints, only one $Y$ vanishes. All the terms are analytic across that endpoint except for the corresponding $\beta s\log Y$. In a coordinate $x$ starting at the endpoint, the singular term is $x^2\log(ax)$ times an analytic coefficient with value a nonzero multiple of $\beta$ at zero. Two successive divided differences [rule this out](Pythagorean/DriftSingular.lean) unless $\beta=0$. The derivative of $s$ is zero there and that of the other squared slope is positive. The identity forces all four offsets equal, so its width is zero.

## Combining the local estimates

The uncorrected bounded coordinates and the upper width bound give a compact set of corrected lifts. Two distinct lifts of one torus value are at least one unit apart in supremum distance. Thus one torus value has only finitely many possible lifts, each with at most finitely many exceptional rays after imposing width at least one. Cover these rays by a fixed number of thin rectangles of arbitrarily small total normalized area. Compactness gives a neighbourhood of the torus value where near coincidences still lie in these rectangles once the fractional coefficients approach their limit.

Use a finite partition of unity on the torus subordinate to these neighbourhoods. Each rectangle comparison bounds the weighted count by the rectangle size times the mean of its partition function, up to a vanishing normalized error. Those means sum to at most one. This argument avoids constructing a joint limiting measure and works for each fixed positive lower bound on the distance from the eight boundary lines.

