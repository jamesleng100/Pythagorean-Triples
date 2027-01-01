# From the two-label cover to a pair signal

This is a plan for the last dynamical implication in the [simplified manuscript](../partition-simple.tex). It uses the [cover by transported lines](transport-route.md) and targets [Lines.PairProblem](Pythagorean/LinePairCriterion.lean). That criterion separates finding a nonzero joining integral from detecting the original test. Thus the two arguments may use different base coefficients. The [work log](work-log.md) records which steps Lean has checked.

Write $\nu$ for the limiting joining and $\mu_x$ for the conditional state over the base of a single slot. For a global phase $\phi$ set
\[
 c_\phi u(x)=\int u(y)\overline{\phi(y)}\,d\mu_x(y).
\]
For a countable list of phases with specified base supports, take the closed span in $L^2(\mu)$ of their restrictions to arbitrary base events inside the specified supports. Orthogonality to this space is equivalent to vanishing of each $c_\phi u$ almost everywhere on the corresponding support. This follows by testing integrals on every base event. Sampling over $\mu_x$ fixes the values of the base-measurable names. The same criterion therefore tests the decoded fibre lines.

Survival gives a nonzero joining integral with a real middle test $f$ and two outside event indicators. Hold two slots fixed at bounded tests. The integral is then a continuous complex linear functional in the remaining slot, by the marginal identity. If this functional kills the residual of a test after projection onto a closed span, but is nonzero on the test, it is nonzero on one of the generators.

## Select a middle section

List the common names by type and then by the countable cover for that type. For each member $\phi$, take as support its covering event intersected with $\{c_\phi f\ne 0\}$. Let $P$ be the closed-span projection. On the part of a covering event where $c_\phi f=0$, every restriction of $\phi$ is orthogonal to the span. Indeed, different common names on the same fibre are orthogonal, while equal names have the same coefficient and cannot be selected there. Consequently $c_\phi(f-Pf)=0$ throughout every covering event. This also works if one name occurs in several members of the cover.

At almost every joining point, all exact middle lines are common. Thus the residual is orthogonal to all exact middle lines. The fibre spanning theorem makes it invisible against the two outside tests. Integration of the conditional laws gives vanishing on the joining. Choose one restricted middle section retaining a nonzero integral. Its type and covering member are now fixed.

## Select a first label

For each first covering member of the same type take its transport group paired with the fixed middle member. Project the outside first indicator onto the closed span of **all** first labels of these groups restricted to arbitrary base events. The residual is orthogonal on typical fibres to every common first line of this type, by the covering property.

On each conditional triple where the middle member is used, either its phase is orthogonal to every exact middle line, or the phase has a match. In the first case spanning again makes the integral vanish. In the second case the first partner has the fixed type. Replace the middle phase by a constant times the inverses of the two partner phases. Independence of the first and third slots now factors the integral, and the first factor is zero by residual orthogonality. This leaves a single first label and one transport group with nonzero integral.

## Select a middle label in that group

Use the span of the labels in this group for which $f$ is not centred over the base enlarged by that label. Centring would imply that the conditional coefficient of $f$ is zero. On the selected middle event the section agrees up to a fibre constant with one of the labels, and its coefficient against $f$ is nonzero. It must therefore agree there with a label included in the span. Any vector orthogonal to the span is orthogonal to the selected section by conditional integration. Thus the section belongs to the span and a single restricted label still has nonzero integral.

The real or imaginary part is nonzero. A constant rotation of the outside test permits use of the real joining criterion. This produces a pair signal together with failure of centring, which is the input to the finite-orbit argument.

