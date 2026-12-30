# Finite affine cycles, cofactor comparison and homogeneous dilations

Independent mathematical check, verification worker, 2026-12-30 10:25 UTC.

Files in exploration/simplification-dec30 and Git blobs reviewed.

* squares-metabelian-cycles.tex, 95c8d3a3da5bedc1207ad1a601bef22fed97dda2
* squares-metabelian-profiles.tex, bdd80c3c446ef92282d4745a28a6317315d0f72f
* squares-real-vector-profiles.tex, eb7e12850b72f80c4fb048433da2b7c9f409c2bb (dependencies of the extension)
* nil-dilations.tex, b473c5939c450dfae5a5c7857f851f6bd4581024

I found no new gap in these sections. The affine argument assumes the preceding square-condition, cofactor and translated-product estimates. The homogeneous dilation argument uses the same external theorems as the concentration review in note 148.

## Why all 32 terms survive

For the four-edge path labelled by $j$ and common $i,k$, substitute $h=g r_j r_i^{-1}$. Its four marks in the integrand become
\[
 E(h r_i r_j^{-1},j)\, E(h,i)\,
 E(h,k)\, E(h r_k r_j^{-1},j).
\]
Averaging over $i,k$ gives the square in the argument. The first moment of the quantity squared is a square of incoming degree, by translating $h$ to $h r_i$. Removing $i=k$ costs at most $1/n$ in the initial average and deleting $i,k$ in the second step costs at most $2/n$. The second square uses right translation by $a_j a_l$ and commutation of the two $a$'s. These elements are in the commutator subgroup since $v_j$ has the same abelianization for every $j$. Right translation by all the required words is covered by the prescribed approximate invariance. For instance $a_j a_l$ has presented length at most 16. Quotienting the free metabelian group by a relation among the eventual generators costs no extra total variation. Setting marks equal to zero outside the finite support is permitted.

At a base point $g=(x,r)$ put $U=rm$ and $V=n-xm$. The two numerators divided by the denominator $C_g$ use the coefficient rows
\[
          (1,t_j)/s_j,\qquad (t_j,-1)/s_j
\]
on $((U^2-V^2)/(U^2+V^2),2UV/(U^2+V^2))$. Relative to the original pair of rows for $t=s=1$ this is a rational rotation close to the identity. If the desired rational unit multiplying $(1+iw)/(1-iw)$ is $z$, then $(1+z)/2$ on the parameter pair gives that unit by $a/\bar a=z$. This remains continuous near the identity over all the prescribed completions. A common scalar in the matrix is harmless because the three forms are homogeneous and the displacement uses their ratios.

The two paths between adjacent vertices have common target $y a_j a_l v_1$. Giving them opposite orientations and joining successive vertices gives a closed walk of length 32. The $F(C_g)$ and $F(A_{g u_j})$ terms cancel separately at the two vertex types. At a positive affine height $r_g$, the remaining form $A_{g u'_j}$ has centre $x_g-r_g/t_j$ and height $r_g s_j/t_j$. On the path using $j$ the four outgoing source heights before this final multiplication are the initial height times
\[
                 1,\qquad s_j/s_i,\qquad s_j/s_i,\qquad s_k/s_i .
\]
Multiplying by the appropriate $s_\ell/t_\ell$ gives exactly the four listed heights. For generic $i,k$ these functions of $t_j$ are nonconstant and pairwise different. Distinct $j$ are independent variables on a rationally parametrized conic. When two occurrences have the same path label and position, their initial translations differ since the generic $a_l$ are distinct. Translation differences of starting points with the same height persist unchanged through identical right multiplications. Equality of positive heights and centres is necessary for proportionality of the forms. This checks pairwise nonproportionality simultaneously on the finite family of possible walks.

## Extension of the analytic comparison

The dimension changes from 3 to $k=32$ before any growth variable tends to infinity. This is essential for the estimates. The product of cofactors satisfies $D\ll Y^{k\beta}$ with $k\beta<1$, so after reducing the saving exponent all lattice errors retain a fixed power saving. The number of assignments of a fixed small vector to root lattices of combined index $D$ grows at most as $(2k)^{\omega(D)}=D^{o(1)}$. The large-prime events reduce to a single prime per slot for fixed forms at all sufficiently large scales. Bad content, resultant and discriminant primes can all be included in the fixed modulus. At every remaining split prime the root lines have disjoint primitive reductions. Two rationally inequivalent forms cannot share exactly one complex root since each has irreducible quadratic discriminant type $2$. The proportion excluded in the local sieve is $(2k)/\ell-(2k-1)/\ell^2$. Prime density $1/2$ gives the required product of size $O(T^{-k})$, after the local normalization and divisibility corrections from the original comparison. Primes through $2k+1$ were removed in advance. In the Fourier step the sequential $L^2$ approximation permits each cutoff to depend on all previous uniform bounds. The local restoration uses a fixed finite number of slots. A single split line of valuation exactly one still has probability $\gg 1/\ell$, with all other slots units.

For the analytic family with weights $a_i=c_i Q_i^2$, the kernel is exactly the space $\mathcal R$ of constant relations. In the coefficient of the next lower power of $\log \rho^2$, the function $Q_i(1,w)^2\log |Q_i(1,w)|$ has a logarithmic singularity in its second derivative at a simple real root. Other terms are analytic there. After deleting that term the identity extends across the root along the real line. This proves the claimed kernel and makes the compact-family sublevel bound valid following orthogonal projection of the constant part. In the monotone case take $r=\dim\mathcal R^\perp$ independent points in each patch. The determinant in that space is a nonzero polynomial there, so for a sufficiently small fixed threshold its exceptional measure is arbitrarily small even after restricting to each of finitely many positive-mass patches. The ordered-box estimate uses one diagonal coordinate and $k-1$ difference coordinates of range length two. Hence $2^{k-1}$ times the largest conditional prime atom suffices. This can be made arbitrarily small before fixing the spacing of the finite prime lists. Every perturbed evaluation annihilates $\mathcal R$, bounding the grid error by the distance from $\mathcal R$ times the grid diameter. Monotonicity with fixed signs bounds the absolute differences from the common intermediate vector. The determinant bound then absorbs the grid error on choosing the grid sufficiently fine. A single evaluation at a fixed interior point now gives the one-slot contradiction even when $\mathcal R$ is large, since every weight is nonzero.

## Order of choices in the specialization

The lower bound on the reciprocal sum survives deletion of the largest primes $p>X^{1-2\epsilon}$ and all exceptional sets of reciprocal mass $o(1)$. The single edge probability then uses two lines of index $p$ with shortest lengths $\gg\sqrt p$ by nonvanishing of the integer quadratic on nonzero lattice vectors. The summed relative error is $o(1)$ for every fixed frame because $p/Y\le X^{-\epsilon}$. The leading density is independent of the fixed matrix and class. The number of labels is chosen before the frame specialization.

For forcing the square-condition indices, the enlarged fixed prime set absorbs the determinant divisors of every specialized matrix. Outside it the invertible change of variables preserves the one- and two-modulus Haar computations. For truncated valuations at powers through $Y^{2\xi}$, summing individual residue errors even with the crude bound of $Y^{8\xi}$ classes per pair leaves a power saving if $\xi$ is chosen sufficiently small. Equivalently one can use the normalized discrepancy $O_m(d/\sqrt Y)$ in total variation at modulus $d\le Y^{4\xi}$ by tiling with a fundamental square. The centre for each edge includes the newly fixed valuations outside $P$, whose prescribed class is independent of $b$. Terms larger than one at primes beyond $Y^\xi$ cost $o(1)$ for every fixed frame by summability. These arguments allow a common asymptotic tolerance before the matrices are chosen. The deterministic main term is affine in the transformed first weight, so the grid comparison across the finitely many $b$-classes is uniform even for coefficients growing with the scale. No uniformity in a growing sequence of frames is used. Thus the fixed positive mean retained after the exempt indices genuinely leads to a marked cycle for one nonexempt index. Each resulting walk has a fixed enlarged threshold after clearing its denominators, and a finite union of vanishing estimates suffices.

## Homogeneous dilations

The independent version in nil-dilations.tex passes the same tests as the concentration argument in note 148. A few details checking its additional assertions follow.

* Reduction of the based polynomial sequence modulo the sequence lattice changes no evaluated coset, since all integral dilations preserve that lattice. It keeps all later top rational numerators bounded. In a rational graded subgroup, the restriction to a single grade of a horizontal functional still kills brackets. Removing the rational and slow factors on opposite sides of the current middle factor gives the required graded subgroup by additivity of that single functional.
* The finite-index power subgroup is stable under all integer dilations. Each conjugation by a fixed rational residue representative maps it into the original lattice once the exponent clears the finitely many denominators. The product box in Mal'cev coordinates has null boundary, also after pullback by each fixed dilation since the induced map is Haar preserving and surjective.
* For bounded agreements the ambient branch list may have size depending on the chosen cover. The number of admissible lattice elements at a single point is bounded by the size of $\Gamma\cap D^{-1}D$. This latter bound uses only the original bounded representative set. On the closed box the limiting branch incidence conditions are closed, and the bounded-density sublaws give the branch assertion without imposing an independence assumption on the agreements.
* For real unbounded agreements, taking the $t^2$ coefficient commutes with substitution of the dilated box variable since that substitution is independent of $t$. The highest weighted part under right lattice multiplication changes only by $d^r$ in weighted degree $r$. Thus a fixed pair of surviving nonconstant branches determines at most one positive ratio $d/e$. The purely constant case contributes at most one value per ordered pair of branches. For the local fractional-part estimate the joint agreement set lies in $0<v/N\le1/\max(d,e)$, giving exactly the displayed normalization. The elementary bound of four unit square roots covers $p=2$ and all small exponents.

