# Pythagorean triples and finite colourings

**Research draft for independent checking.** The main claim is that every three-colouring of the positive integers admits a monochromatic solution of $x^2+y^2=z^2$. The arbitrary finite-colour problem remains open in this draft.

- [Three-colour manuscript](three-colours.pdf) contains the argument through Theorem 12.1 and Corollary 12.2.
- [LaTeX source](three-colours.tex) and [sections](sections) for the manuscript.

## The three-colour argument

In a hypothetical avoiding system, the expected number of equal pairs per triple is at most one. Leng's common weighted average gives a lower bound of one for three colours. Equality forces balance and rules out rainbow triples in that limit. The argument uses the resulting restriction on all three positions.

1. Sections 1–3 review the literature and derive the inverse theorem for perfect correlation. The four rational rotations in Lemma 2.3 are used again in the contradiction.
2. Sections 4–7 prove the weighted estimate, the consequences of equality, and their extensions to a tower of factors.
3. Sections 8–9 construct a common family of orthogonal phase lines for conditional triple correlations. Theorem 9.1 uses extensions of the original system. The two conditioning arguments for the crossing of two arrays are important points to check.
4. Sections 10–12 treat a closure property of events, classify the needed colour constraints on compact group cosets, and obtain the contradiction. The finite and infinite groups require different arguments.

The equality case of the pair bound uses three colours. With four colours the pair bound can be strictly below one.

## Background

Section 1 discusses [Leng](https://arxiv.org/abs/2609.34676), [Wesley](https://arxiv.org/abs/2609.39063), [Frantzikinakis, Klurman and Moreira on pairs](https://arxiv.org/abs/2309.10636) and [generalized pairs](https://arxiv.org/abs/2407.08360), and [Frantzikinakis and Mountakis](https://arxiv.org/abs/2508.09778). The full [bibliography](sections/references.tex) also identifies the work on Rokhlin's problem used for the operator argument.

## Reproducing the files

With GNU Make, pdfLaTeX with the packages in `three-colours.tex`, and Python 3.8 or later, run

```sh
make -j2 all check
```

The Python checks verify the rotation offsets and test the prime descent construction up to one million. They check particular arithmetic steps only. All arguments, including the measure-theoretic ones, require mathematical review.
