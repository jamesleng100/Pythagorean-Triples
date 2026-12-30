# Audit of type alignment and the ordinary characteristic factor

Verification worker, 2026-12-30 04:57 UTC

I reviewed the printed type-alignment and ordinary-characteristic arguments against their cited prerequisites. The estimates use the ordinary triangle, $P_1=2mn$, $P_2=m^2-n^2$, $P_3=m^2+n^2$. The hypothesis on the relative system is $M(X\mid B)$. No special ergodicity or finite-rank hypothesis is needed at the two endpoints. I did not identify a logical gap in these arguments. This assessment is conditional on the cited earlier theorems. In particular it does not independently establish all the arithmetic behind the moving-target theorem.

## Shift of the type functions

Put $X'=(u,\theta)$ and $B'=(a,\theta)$ with the measures in the type-alignment section. In the notation of that section $X',B'$ play the roles of $X,B$. The factor $\mathcal P(X')=B'$ follows from the countable-index extension argument in the Euler-marks section. The full Euler transport of the type functions is required in addition to the partial shifts used to detect their spectrum.

Here is a check of continuity on the relative product. On $(B'\times_A Z)_i$ write $g=g(a,\theta)$ bounded and supported on finitely many graphs and $h=h(z)$ bounded. Strong convergence of $B'$-translates gives convergence of their products with any of the $Z$-translates of $h$ when the latter vector is kept the same on the two terms. The bound is $\|h\|_\infty$ times the $B'$-norm difference. After fixing the limiting $g'$ the other error has square
\[
\int \left(\sum_\theta |g'(a_i(z),\theta)|^2\right)
           |h_n(z)-h'(z)|^2\,d\zeta(z).
\]
The weight is integrable, and the second factor is uniformly bounded and tends to zero in measure. Hence the expression tends to zero. The bounded product tests are dense by finite-measure exhaustion and the rectangle algebra. Joint strong convergence with adjoints therefore carries commutation with multiplication by $\theta_i(z)$ to the limiting Euler operators. In this argument the Euler maps already exist on both factors and respect their projections. Equivalently, take the closed set of tuples of transformations of $B',Z,A$ preserving the projection equations and commutation with each of the three multipliers. This set contains the actual tuples and hence almost every tuple under the joint limit law. Disintegration gives the tuple shift on the entire list in counting measure.

## Conditioning to obtain isomorphisms

Sample the joining parameter $p$, then $c$ with its conditional law given $(a_1,a_2)$, independently of all other data given these two coordinates. The conditional distribution of $(u_1,u_2)$ given $(c,a_2)$ is the product of the two original conditional laws, with $a_1=S_c a_2$. Given $z$ as well, each single marginal is unchanged, since $z$ determines both projected coordinates and the law of each $u_i$ over $z$ only depends on $a_i(z)$. No such claim about the joint law given $z$ is necessary.

For a fixed source type $\theta$ condition on $\theta_2(z)=1$ at $(c,a_2,\theta)$ whenever the event has positive mass. Each single marginal remains prescribed. The pair law is absolutely continuous with respect to the prior product by conditioning on a positive-probability event. The atom definition ensures that the source class is nonempty with positive probability even given $(c,a_2,z)$ on this event. Every one of its members is exact on this event by the indicator rule. On matches, the partner tuple is $S_c\theta$ by the common conditional law of $c$ for the three couplings. Thus the target indicator $(S_c\theta)_1(z)$ equals one almost surely on the conditioning event. This reasoning also covers draws with an empty source class since the target indicator depends only on $(c,a_2,z,\theta)$. The target class therefore always maps back into the source class on the event. Consequently the classes are in bijection or simultaneously empty.

A word in one class and the corresponding words in its partner classes still give a constant product, by multiplying the individual match equations with the word's integer exponents. If one word is constant, independence of the other two slots forces both of them to be constant. This proves isomorphism of the generated groups. Moreover every nonzero word in a class is itself a nonconstant occurring line, by simultaneous exactness of the class on a positive conditional event. Pair independence makes it centred. This last point is essential for the collision estimate on the words in the ideals.


## The two transfers from the ideal bundle

For fixed $I$, $V_r$ acts over $T_r^{-1}$ on the base, preserves $I$, and commutes with the action of $G_I$. For $U_r=l_{r,I}^{-1}V_r$ this gives $U_r(l_{r,I}v)=V_r v$ even when $A_I$ is nonabelian. Neither transfer uses a cocycle identity for $U_r$.

If the escape condition fails on any nonzero $v$, the image of $\gamma_I(r)$ modulo the stabilizer of the $K'_I$-orbit has a fixed atom of positive upper probability. The atom lemma and finiteness of $K'_I$ give full-sequence tightness of $l_{r,I}v$ in the fixed fibre. On any positive-measure set of failure take a finite positive-measure restriction, choose one offending $v$ at each point, and normalize. All selections here can be made by countable tests. Truncate the finite input lists to a fixed length at small cost, apply tightness of $U_r$ to each list member and then truncate the output indices in the ordinary list. Indeed a graph over a finite-measure domain has finite counting measure. Its images are dominated by counting measure and tight in an exhaustion by finite-measure sets. On any such fixed truncation the tails of every measurable index have vanishing measure. The same argument applies to the initial index. For one of the finitely many input and output pairs a positive upper probability of agreement survives. Project the fixed initial distribution to $U$, truncate its density by a large constant, and change variables by $T_r^{-1}$. The resulting bound is a constant times the conditional mean square for two centred tests, because equality of phase lines gives modulus one. This contradicts $M1$.

For the inclusion $N^0(x,I)\subset\mathcal L_{2,u}$ take a fixed ordinary index $F$ on a finite positive-measure part of its membership domain and continue by a constant off its original domain. Use again a normalized initial law. For each error tolerance the lists $(c_j,w_j)$ in the formal test can be selected measurably. Finitely many omitted scales can be covered by adding the values $d^2l_{r,I}v$ with denominator parameter $c=a^2$ for their finitely many samples. Truncate the number of list entries and the $c_j$ before applying tightness of $U_r$ to the $w_j$. This yields finitely many ordinary-index outputs. On success one has
\[
d^2 V_r v=(a^2/c_j) U_r w_j,\qquad c_j\mid a^2 .
\]
One measurable $c_j$th root of a representative of each such output suffices. Its $a^2$th power then has the required class, regardless of any torsion. This comparison with the resulting finite list is a condition on the original $u$ and sample alone. If $p(u)$ is the fixed projected initial density, restrict $F$ to $\{p\ge\delta\}$ and use the constant elsewhere. Include the constant in the target list. Under the original law on $u$, failure now costs at most the previous error divided by $\delta$. Changing variables from $u$ to $T_r^{-1}u$ gives the power test exactly. Let the errors shrink with $\delta$ fixed and exhaust by $\delta=1/j$. This proves the inclusion for the initial law. A countable cover gives it for every label almost everywhere.

## The independent triangle and the moving target

At a marked weighted failure of membership at leg 1, truncate the two leg type indices to a finite list and apply the return result. The remaining domains in $(u,\theta)$ have finite counting measure. Lifting the second point conditionally to $\widetilde X$, one has for each fixed sample a submeasure on $x_2$ dominated by the graph measure of that section, hence by $\widetilde\mu$. The same holds on the chosen finite domain of $x_1=T_r x_2$ by invariance. Any sample dependence of the selected data is permitted by these dominations.

Adjoin a second independent triangle at the same scale. With $s_0$ from this second sample, set $x_*=T_{s_0/t}x_2$. At each fixed pair of samples the submeasure there is dominated by $\widetilde\mu$. Its average can be confined to a finite domain with arbitrarily small loss by tightness on the fixed $x_2$ domain for $s_0/t$. This law and the laws of $s/s_0,t/s_0$ are in the family used in the centre theorem. At the projection $u_*$, the original first two slots have times $s/s_0,t/s_0$ while the third slot has time $1/s_0$. Thus the third phase pulled back to $u_*$ gives a target $w(x_*,s_0)$ independent of the primary triangle when $x_*,s_0$ are fixed.


If one fixed word $P\in\mathbb Z[H]$ annihilates precisely one leg label, the transported nonzero word from the other leg hits $Pw(x_*,s_0)$. To bound this, drop all weights after restricting to the fixed finite domains. The distribution on $x_*$ for each pair is dominated by $\widetilde\mu$ there. Truncate the ordinary input index at $x_i$ by the same domination and invariance. Truncate the projected density at $x_*$ by $C$. For one remaining input test $f$, two independent primary triangles hitting the same target at fixed $x_*,s_0$ imply equal transported lines. By Cauchy–Schwarz the squared integrated hit probability is bounded by the domain mass times
\[
 C\mathbb E_{d,d'}\left\|
     \mathbb E(T_{d/s_0} f\ T_{d'/s_0}\bar f\mid U)
                                      \right\|_2^2,
 \quad d=s\ \text{or}\ t.
\]
The common denominator drops by invariance. The uniform second-test estimate in the four-position section now applies to $G=T_{d'}\bar f$. It is important that the second sample supplying $s_0$ was fixed before drawing these **two** primary triangles for the collision bound. No independence between the primary sample and a selected ideal is claimed. Summability of the metric weights gives vanishing mean ideal distance. Ideal return then gives a common active ideal outside vanishing mass.

For each fixed pair of samples the retained input laws of $(x_i,I,v_i)$ are dominated by their individual finite graph measures over $x_i$, since $I$ is read from $v_i$. Applying the two tightness estimates at $s/s_0,t/s_0$ to the full fixed graphs bounds both losses even though the success event depends on the samples. At $x_*$ both normalized outputs belong to fixed finite index segments over a fixed finite domain in $\mathcal B$. Also the submeasure on $(x_*,I)$ is bounded by $\beta$ for every fixed pair of samples. The common ideal is transported unchanged and $\beta$ is invariant. This gives a positive lower bound along a subsequence for the integrated success probability with unrestricted independent triangles and $\beta$ on the finite domain. In particular the reverse Fatou inequality is applied to a bounded function on a fixed finite-measure space.

Fix $(x_*,I)$ in that domain where the transfers hold and upper success probability is positive. Fix two entries from the finite lists on a subsequence, then choose $s_0$ at each scale retaining at least the average success probability. Left multiplication by $l_{s_0,I}$ converts the two operators to lifts of $\gamma_I(s)E,\gamma_I(t)E$ with one finite error set. The target depends only on the scale. The formal cyclic lemma now places both entries in $N^0(x_*,I)$, which is $A_I$-stable. Their images under $l_{s/s_0,I}$ and $l_{t/s_0,I}$ belong to $\mathcal L_{2,u_*}$ by the transfer. Pulling back the assumed failure gives a contradiction at the chosen leg. Both legs work, and the actual group relation gives the third entry.

## From an ordinary mean square to a marked match

The first mark $w_{m,n}=\overline{C_{m,n}(b)}$ at the initial $B$-point gives the conditional mean square in the joining integral. A nonzero value has a nonzero summand from a fixed triple of list indices, since pairwise independence, uniqueness of matching and Bessel give an absolutely summable expansion of absolute sum at most one. A constant term vanishes when one input is orthogonal to $Z_2\supset B$. The fixed summand is itself the joining integral of $w\prod_i a_i(u_i)\chi_i(y_i)$. Indeed the product of these listed phases has conditional integral equal to the matched constant on a match and zero otherwise. After returning to actual averages the approximate-product error goes to zero by the actual-phase theorem. Hence the exact-product event with all coefficients nonzero has positive lower probability along a subsequence.

Re-sate with $Y\mid U$ as the starting system and include the two marks for this event and its constant product. The fibre law over the enlarged base still projects to $\eta_u$. The indicated phases remain defined and nonconstant on their old domains, with unchanged coefficients. The vanishing squared distance from the marked constant on the event passes to the joining by products of fixed bounded single-state tests and the marks. In the limiting conditional triple it is therefore a match. The nonvanishing coefficient test is a single-state test against the marked event. Type alignment places the chosen phase line in $\mathcal L_2$ on a positive-measure domain where its coefficient is nonzero. Restricting to that measurable domain and continuing by the constant elsewhere gives a passing phase. Its coefficient must vanish by orthogonality to the universal power factor on this admissible extension, a contradiction.

The same proof works with any chosen input orthogonal to $Z_2$, since the alignment conclusion is simultaneous in the three slots. Thus the characteristic-factor identity itself can be deduced without the earlier splitting theorem by telescoping the three replacements. The splitting theorem with its drift criterion is still used for the stated test of individual functions. The observation about residual old blocks follows from the projection assertion in the canonical splitting proof and the activity criterion on the simultaneous sated object.


## Reviewed files and SHA-256 digests

```text
5d11523f6ff63d53f8822c85c2f174fd002969ba5ea8351cac52c82148fe31e1  sections/type-alignment.tex
6924eb2673ff6adbefa0ade8dcbd7dbf03a7fa9df977ba90e4edf26314f0a80f  sections/ordinary-characteristic.tex
7f62444f4ec264cac560e978788044b6f56c70d24061957ecc35f173db994c2f  sections/actual.tex
3fd983d17e7d9218d90f8e547e467a06214a5fabfa704a43f1e4e7b8391218d7  sections/power-criterion.tex
20dc07565d21b61fd235570b6deff1cdadb025eb7687862012d33a83d879bd8a  sections/universal-power.tex
099fa42c19c45fa23cc629e71088092ff34a23e35af5117dbe4f786cb4d9d9af  sections/four.tex
186c3d014beec3154b3080266520d034fae705a3f7e0ab4c967996793a714ec4  sections/ideal-centres.tex
323e595b8158f829ad3b17e2f3f914c0cb72745d92112ad05cdca13f31186b25  sections/ideal-return.tex
aad18fb9931282b0cace0967d5c31290dc7fc9912578728f363c8ae0250dc3e9  sections/ordinary-formal-N.tex
```
