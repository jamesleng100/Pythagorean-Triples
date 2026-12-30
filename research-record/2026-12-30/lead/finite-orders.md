# Three-square experiments with actions of small exponent

Take the ratios $u=x/z$, $v=y/z$ for a nonconstant solution $x^2+y^2=2z^2$. In a probability action put $G=2\,1_E-1$. The probability $m$ of a monochromatic triple satisfies
$$
  1+8m=\|G+T_uG+T_vG\|_2^2.
$$
In particular it has the same value for the reciprocal pair $(1/u,1/v)$, since taking the inverse of each of the three ratios preserves its real correlation. This legitimizes the reciprocal constraints for a hypothetical two-colour avoiding action. It does not make reciprocal triples solutions, or give this symmetry for one prescribed colour.

The programs in this directory test two different consequences.

* The search in `both_directions.py` and `boolean_check.py` uses rational indices of height numerator times denominator, with both orientations of the constraints. The 4-core at height 50,000 has 4,627 vertices and 12,048 constraints. It admitted a two-colouring in the search. At 75,000 the 12-second check was inconclusive. A core is obtained by repeatedly deleting vertices of smaller degree and their incident edges. Satisfiability on a core alone says nothing about the existence of a colouring on the whole set.
* The finite-order searches use the spectral multiplier $|1+\chi(u)+\chi(v)|^2$. In order four this is 1 if the phases contain an opposite pair, 9 if all three are equal, and 5 otherwise. In order three it is three times the number of agreeing pairs. These formulas give finite sufficient conditions for a positive monochromatic probability. The spectrum can include infinitely many characters. Restricting to the subgroup spanned by the finitely many tested primes makes the check finite.

The early fourth-root test used 61 smooth progressions and recovered a strictly positive lower bound. Later searches use the rows already present in the prime-colouring certificates, with the primes ordered to close constraints early. A list of 98 progressions on 27 primes gives a minimum total of at least 8 for the fourth-root score $(|1+\chi(u)+\chi(v)|^2-1)/4$. A separate cube score gives 9 for a constant triple, 4 for exactly one agreement, and 0 for three different values. This score also has a density interpretation on a three by three array of translates. The search code is exploratory. The final arithmetic for the paper should be run through dedicated independent checkers.

The general spectral problem is to find weights with the mean of $|1+\chi(u)+\chi(v)|^2$ uniformly greater than 1 on every multiplicative character. The computations here for small orders leave this question open.
