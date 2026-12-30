# One-point version of the ordinary criterion

Verification, 2026-12-30 05:14 UTC. The one-point test passes my checks with the canonical model and the exact square bound. All statements about the supremum and its attainment extend to $L^2$ inputs by the same argument.

The return event is measurable because comparison of the countably many Fourier coefficients gives a jointly measurable nonnegative function continuous in the translation variable by the uniform summability of the weights. Its minimum is attained by compactness. The two independent draws from a returning kernel cancel the common translation and give a recurrent kernel with positive rank-one first coefficient.

In the other direction a multiplicative choice of representatives on the actual label group puts the transported coordinates in affine form. The linear pullback transports $M_{T_db}$ to $M_b$, and the scalar part is a character of $M_{T_db}$. Choosing a member of $K_b$ first makes the pullback of the selected target label equal to $d^2v$. This is permitted since every member of $K_b$ preserves the joint law with $x$, hence the conditional law given $x$. Extending the character part to the rationalization gives the required common translation on restriction to the selected rational line. The lifted affine map intertwines restriction to the actual groups, so it preserves the Haar laws of the cosets of extensions. Existence of this translation on each successful fibre suffices, avoiding any simultaneous choice of compatible lifts. The conditional support at $t=a/c$ has cardinality at most $c|O|$, since the $c$th power is a value at $av$. This also covers $a=0$ by direct evaluation.

A maximizing orbit exists fibrewise by square summability. Countable enumeration gives a measurable choice, proving attainment by one kernel. The family of generators is invariant since composition with a fixed time just transports the base domain and the return test. Testing by bounded multiples from the base gives the stated least-factor criterion.

There is a further consequence of the matrix bound. For any returning one-point kernel, its first coefficient $h$ belongs fibrewise to the active span and satisfies
\[
    \sum_{O\ {\rm active}}\sqrt{|O|}\,
                   |\langle h,\Phi_O\rangle_{L^2(\mu_b)}|\le1 .
\]
Indeed the square kernel is $h\otimes\overline h$, so the weighted absolute sum of its matrix coefficients is the square of this sum. On fibres where $h$ is nonzero the range identifies the active-span assertion, which is immediate also on the remaining fibres. Thus only a single maximizing orbit is needed even though the test permits general probability kernels.

## Source digests at review

```text
78af1b8327e42036dd4196d54b30eb688b188205cac0127ac9914a3ed123d6ec  exploration/lead-dec30/ordinary-one.tex
95b08a28c37358eaa663e6a5507e9fd4bc33c9b27bbd0e468cc7552cad2671d9  sections/ordinary-square.tex
7f62444f4ec264cac560e978788044b6f56c70d24061957ecc35f173db994c2f  sections/actual.tex
20dc07565d21b61fd235570b6deff1cdadb025eb7687862012d33a83d879bd8a  sections/universal-power.tex
```
