# Pythagorean triples and finite colourings

**Research draft for independent checking.** The [full manuscript](pythagorean-triples.pdf) proposes a proof for every finite number of colours. Theorem 37.9 in [Section 37](sections/sensors.tex) gives the partition regularity claim and its measure-theoretic strengthening. The argument is provisional and needs independent mathematical review.

- [Full manuscript](pythagorean-triples.pdf) and [LaTeX source](main.tex)
- [Shorter three-colour proof](three-colours.pdf) and [LaTeX source](three-colours.tex)
- Both versions use the same [source sections](sections).

## The finite-colour argument

The proof uses the common weighted average from Leng's two-colour result. For arbitrary finite colourings the main task is to understand the extra correlations that survive after the pair estimates.

1. Sections 4–9 give the pair estimates, the tower of factors and a conditional inverse theorem. Theorem 9.1 describes triple correlations by matched phase lines on an extension.
2. Sections 26–27 refine the description on ergodic components. If the monochromatic probability were zero, two different entries on a finite list of phase lines would have to match in a specified region.
3. Sections 28–34 use the arithmetic from the middle sections to control how the labels move. Corollary 34.2 reduces the problem to excluding elements of finite order in the groups of matched lines.
4. [Section 36](sections/torsionreduction.tex) reduces that issue to a scalar equation in each positive characteristic. [Section 37](sections/sensors.tex) treats that equation using linear forms, multidimensional Szemerédi and an [algebraic group configuration](sections/slopes.tex). The proof ends with a comparison of field degrees at two different large primes.

## The three-colour argument

In a hypothetical avoiding system, the expected number of equal pairs per triple is at most one. Leng's common weighted average gives a lower bound of one for three colours. Equality forces balance and rules out rainbow triples in that limit. The argument uses the resulting restriction on all three positions.

1. Sections 1–3 review the literature and derive the inverse theorem for perfect correlation. The four rational rotations in Lemma 2.3 are used again in the contradiction.
2. Sections 4–7 prove the weighted estimate, the consequences of equality, and their extensions to a tower of factors.
3. Sections 8–9 construct a common family of orthogonal phase lines for conditional triple correlations. Theorem 9.1 uses extensions of the original system. The two conditioning arguments for the crossing of two arrays are important points to check.
4. Sections 10–12 treat a closure property of events, classify the needed colour constraints on compact group cosets, and obtain the contradiction. The finite and infinite groups require different arguments.

The argument at the first step of this outline uses special features of three colours. With four colours the pair bound can be strictly below one.

## Further results and limitations

The full notes separate three questions.

- **Recurrence.** The extension of recurrence to every positive-measure set in an arbitrary action is false. Section 1 gives the solenoid example and explains the relevant finite-cover condition.
- **More colours.** Sections 13–24 treat structured actions, including affine actions on connected compact metrizable abelian groups with Haar probability. An action by scalars on the dual of a vector space is treated separately in Section 14. The later argument for general systems also applies to disconnected groups.
- **Inverse theorems.** Section 25 gives a counterexample to ordinary convergence of the general correlation, and a candidate minimal characteristic factor with proof for connected affine Haar actions. Section 26 refines the conditional description of Theorem 9.1 by ergodic component. For the weighted averages [Section 38](sections/intrinsic.tex) proposes an intrinsic two-way criterion on the relative square. Theorem 38.1 identifies a minimal factor for conditional mean-square error and a sufficient factor for scalar mean-square error. A general intrinsic classification for the ordinary unweighted averages remains open in this draft.

Section 1 discusses [Leng](https://arxiv.org/abs/2609.34676), [Wesley](https://arxiv.org/abs/2609.39063), [Frantzikinakis, Klurman and Moreira on pairs](https://arxiv.org/abs/2309.10636) and [generalized pairs](https://arxiv.org/abs/2407.08360), and [Frantzikinakis and Mountakis](https://arxiv.org/abs/2508.09778). The full [bibliography](sections/references.tex) also identifies the work on Rokhlin's problem used for the operator argument.

## Reproducing the files

With GNU Make, pdfLaTeX with the packages in `main.tex`, and Python 3.8 or later, run

```sh
make -j2 all check
```

The Python checks verify the rotation offsets and test the prime descent construction up to one million. They check particular arithmetic steps only. All arguments, including the measure-theoretic ones, require mathematical review.
