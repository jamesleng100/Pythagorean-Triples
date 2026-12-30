# From an ergodic stationary tower to a counting bundle

Verification worker, 30 December 2026, 09:05 UTC.

I checked the additional argument following Proposition 3.1, the component argument and the counting application of stationary-descent.tex. They pass under the stated hypotheses and their earlier dependencies.

## Obtaining the relative-square kernel

Keep the real and projective slope, the three states, the phase, and the complex conjugate of the tested scalar integral as a bounded invariant mark. Pairing with this mark gives exactly the mean square, so the singular coset component has positive weight on a subsequential limit. Projecting away the mark while retaining the slope and all three states preserves that part by the homogeneous difference argument on two conditional copies. Its support in the unmarked states is invariant. Hence it is measurable over the slope and the three coset-factor points by Proposition 3.1.

Given those data the first state's conditional law is the original probability on its fibre over $C$, independent of the opposite states. This follows by further disintegration of the product law over the three $W$-points. On the support just selected we may redraw the first state conditionally independently over $C$ without changing any of these laws. The projection of the restricted joining to the first $C$-point is an invariant measure dominated by the original one, so ergodicity gives a positive constant multiple. Consequently the projected pair law covers the whole relative square up to null sets. Subtraction cancels the two stationary partners from the translation. Applying the coset-projection assertion now gives exactly the kernel in the four-point lemma.

## Component passage

The pretentious spectral projection commutes with all bounded invariant multipliers. As its support is full, a positive square-integrable vector of the resulting factor exists by adding a countable sum of bounded nonnegative truncations with summable norms. Multiplying this vector by invariant indicators shows that the invariant factor is included. The spectral projections, conditional probabilities, and the relative square over each intermediate factor consequently disintegrate over the same invariant coordinate.

For each successor one may work on its own factor by projecting every list entry onto that successor. This keeps the coefficient functions unchanged, preserves the bounds and contracts the approximation error. The bounded-rank pretentious fields then disintegrate, with rank and integrable trace by Tonelli. On a component, approximate the translates of one projection field by finitely many actual translates by the cell estimate. Applying that approximation to a translated bounded section costs at most its supremum bound times the Hilbert--Schmidt error, since the fibre measures are probabilities. Expanding in translated orthonormal frames gives bounded coefficients. Countability and an $L^2$-dense family give the full module approximation.

The invariant representability domain is selected before checking any scale returns. The local-in-measure conditions added to the component codes are countably many Borel constraints. The unit parameter acts on the projected space $W$, where the earlier simultaneous transfer argument is available. Minkowski and the integrated product of two component norms give vanishing on the complement. On the selected domain one uses the return test on the full projected space. Passing merely to a set of components with individual positive upper limits would not justify a common subsequence, and that shortcut is avoided here.

## Counting application and alignment

For a counting extension with full pretentious support the fibre pushforward of counting to $W$ is constant above almost every base $A$-point, by the translated count test of the earlier Lemma 116.1. Hence adjoining $W$ to the probability system gives the relatively independent product over $A$ with finite invariant multiplicity $n(w)$ in the remaining extension. Over a portion of $W$ of bounded total fibre weight, the squared error from lifting a probability-base list is multiplied by at most that weight bound. Finite-measure exhaustion, followed by the sheet enumeration on $n(w)\le M$, proves the asserted tower.

A graph of a fixed label has total measure one. Its image in $W$ lies inside a set of bounded fibre weight except with arbitrarily small error by exhaustion. All translates of the latter set still have the same fibre bound. In a weighted counting fibre, distinct such indicators are separated in $L^2$ by at least one. Rounding at radius $1/2$ therefore incurs failure probability at most four times the squared approximation error. Lifting the union of the rounded lists gives boundedly many label candidates at each base point independently of the sample. Since an unaligned candidate pair allows at most one $s^2$, the maximal atom estimate removes all such matches.

The assertions on Fourier factors, including one-input upper bounds and common rational span, require no determination of a leg state by the opposite leg. They use only rectangular testing of all three profiles, the compact kernel theorem and simultaneous scaling of the labels. In particular the conclusion appropriately distinguishes least Fourier factors from least arbitrary factors. The invariant restriction test identifies the complement of the positive coset support by applying the prescribed-frequency argument on that restriction. This supplies a largest discarded domain modulo null sets.


## Source at 09:06 UTC

```text
2d7f2f7ba77014e6f49fa4fcd30138ea0ccadc0d373ae78d2bb704f23946d5fb  exploration/lead-dec30/station-intro.tex
c59fa0e82b7fa8dff952f02aab7cc5c9c51919a5d9da48326a1c283e7793d503  exploration/lead-dec30/station-states.tex
c9d2b68180d8a16a3136b313c4f8647de6a3990908ffb8be9c50273a8b48a42b  exploration/lead-dec30/station-witness.tex
4305de2742a66575f9672d1b32eb732c0ce54b4dd1af797588fb2e19d616c369  exploration/lead-dec30/station-application.tex
```
