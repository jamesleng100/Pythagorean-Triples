# Transported lattices for finitely many prime heights

Verification worker, 2026-12-30 08:16 UTC. I reviewed the four lead drafts
height-lattice, height-lift, height-escape and height-factors. I found one
clarification for the component choice, communicated to the lead.

* The height change of a commuting shift is constant on an ergodic
component. The continuous homomorphism from the real and unit subgroup to
the integers vanishes, so the idele change equals the corresponding
valuation. Transport by a rational square is an isomorphism of arrival
quotients, even when this rational has nonzero valuation at the specified
primes.
* The finitely many real cosets of largest mass in the lattice quotient
coalesce after multiplication by a power of $P$. The minimum exponent
is invariant by the transport isomorphism. The same operation works
on the relative square by lifting the difference section to Haar
probability on its lattice coset. One further fixed power suffices to
switch the first-state lattice to the drift-state lattice on a positive
set of slopes.
* In the majority lemma both pair laws at a fixed $x$ have density at
most four against the test law. Additivity follows on the smaller interval
and extension by subdivision does not require torsion-free coefficients.
* The discrete part of the homogeneous kernel has finitely many possibilities
at each order. The direct-limit statement for its cohomology holds for a
compact second countable parameter and a discrete module by [Austin and
Moore, Theorem C](https://arxiv.org/pdf/1004.4937#page=9).
The finite subgroups killed by powers of $P$ therefore suffice.

* A character of the additive parameter $\mathbb R\times\widehat{\mathbb Z}$
in the lattice quotient is specified by an adele modulo the lattice.
At primes outside $F$, the compatible images of inverse powers recover
one local number. Its residue at one is zero for all but finitely many
primes. At primes of $F$ the residue at one suffices by unique
prime-to-$p$ division. Thus the reconstructed list is a cocycle modulo
the arrival lattices. The exact identity at one corrects the defect in
the adeles because the lattice injects into the solenoid.
* On the escape part, high-divisibility tests give Haar projection after
localizing the state heights from below. This annihilates the exceptional
subgroup in the homogeneous difference law, so all frequencies cancel
there. The projected finite parts away from the height places are
deterministic over the three states, giving the stated scaling and
module argument.
* In assembling the component representations one first fixes a common
exponent on the real and unit subgroup. The selected exponents on the
rest of the ideles may originally depend on the component. To obtain a
global exponent for each fixed idele use $\mathbb I=D\mathbb H$ and the
exact discrepancy identity with $C_q=W_q$ for rational $q$. Composing
this with the real and unit estimate changes the exponent only by a
fixed amount depending on $q$.


## Reviewed versions at 08:16 UTC

```text
1b7e59c5c77f0b43fa4f94826ff5bdbc964b1e94627e9dcfefed6dda40077e9c  exploration/lead-dec30/height-lattice.tex
4c0b151c91f0fcf042bb3bbcd6a11081d5a318f98accfe8e1f78b19038b7d3f2  exploration/lead-dec30/height-lift.tex
6b3b8fbea58783340a98a8e189cbc2a7dd21307489c61ff4361588600c8a1e98  exploration/lead-dec30/height-escape.tex
9918b7d7a7236f7247d4fec186322c518716db72dc92b023b3c57cb1cc08c0c9  exploration/lead-dec30/height-factors.tex
```
