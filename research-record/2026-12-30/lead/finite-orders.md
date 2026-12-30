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

## Reproducing the data

In the source repository, run the following from the root with NumPy and SciPy available. The linear program optimizes against character assignments found in successive rounds. Different versions of the optimizer may produce different weights.

```sh
src=research-record/2026-12-30/lead
g++ -std=c++17 -O3 "$src/order_search.cpp" -o /tmp/order-search
OPENBLAS_NUM_THREADS=1 python3 "$src/order_weights.py" 25 3 2.001 .3
python3 "$src/order_inputs.py"
/tmp/order-search 4 8 1 < /tmp/c27-4-0
```

The final lists in the repository already include the weights and targets. The independent exact check `make check-energy` needs neither the optimizer nor this search program. The two runs gave scores at least $160080/80000$ and $8/98$, respectively. Theorem 3.8 derives both single-set recurrence bounds and two-colour statements from the local arrays and these arithmetic facts.

## Fifth powers

For fifth roots of unity, put $r=(\sqrt5-1)/2$. Subtract $1-r$ from each squared length and divide by $r$. The possible new lengths, multiplied by 100 and rounded down, are 1394, 947, 223, 361 and 0. Their weighted lower bound of 101 is in [Theorem 3.9](../../../squares/fifth-power.tex). The table, the early stopping rule and the hand proof for the five by five grid appear there.

The 57 rows use 22 primes. A coarse lower score, with weights initially one, left 12 assignments up to conjugation with sum at most 570. These assignments led to successive optimizations of the weights. At the finer precision the first two optimizations each left one new assignment below the proposed target. Adding these constraints led to the accepted weights in round 2. The search visited 172,435,375 nodes. The separate arithmetic checker uses bit representations of the exponents and directly counts equal and adjacent pairs of fifth roots.

The exploratory grid programs tabulate finite patterns on a torus modulo translation in the row index and other simple restrictions. Counts of representatives are not counts of distinct translation orbits. The two-colour search uses both orientations and records symmetrized autocorrelations, with 10 possible vectors for side five. The single-set search uses one orientation. These calculations suggested the local inequality, whose proof in the paper uses no enumeration. The Gaussian search enumerates primitive progressions supported on specified primes by factoring the middle root in the Gaussian integers. It found no additional rows up to middle root $10^{13}$ on these 22 primes. No completeness claim for these auxiliary programs is needed for the certificate.

For the fifth-power experiments the following commands use the source directory defined above.

```sh
g++ -std=c++17 -O3 "$src/torus.cpp" -o /tmp/torus
g++ -std=c++17 -O3 "$src/tsingle.cpp" -o /tmp/tsingle
g++ -std=c++17 -O3 "$src/order_search.cpp" -o /tmp/order5b
g++ -std=c++17 -O3 "$src/gaussian_rows.cpp" -o /tmp/gaussian-rows
/tmp/torus 5 > /tmp/t5
/tmp/tsingle 5 > /tmp/sing5
python3 "$src/c5.py"
PYTHONPATH="$src" python3 -c 'from order_inputs import write; write(22,4)'
COARSE5=1 /tmp/order5b 5 571 30000 < /tmp/c22-4-0 > /tmp/wit22
OPENBLAS_NUM_THREADS=1 python3 "$src/fit5.py" 2
/tmp/gaussian-rows 10000000000000 < /tmp/c22-4-0 > /tmp/gau-22
```

Use `make check-energy` to verify the final cube, fourth-power and fifth-power certificates on the data in the repository, independently of any weights regenerated by linear programming.
