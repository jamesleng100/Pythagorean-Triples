# Partition regularity of Pythagorean triples

**Start with the [simplified proof for every finite number of colours](partition-simple.pdf).** These manuscripts present proposed proofs. They have received [internal checks](research-record/reviews.md) and still need independent mathematical review.

## 1. Pythagorean triples

[Theorem 1.1](partition-simple.tex#L64) asserts that every finite colouring of the positive integers contains a monochromatic solution of

$$
x^2+y^2=z^2.
$$

The stronger statement concerns any probability-preserving action of the positive rationals under multiplication. For every finite measurable colouring, the probability of agreement at $2mn$, $m^2-n^2$ and $m^2+n^2$ has positive lower limit when averaged over $1\le n<m\le N$.

| Version | Manuscript | Where to start |
| --- | --- | --- |
| **Arbitrary finite colours** | [50-page PDF](partition-simple.pdf) · [single TeX file](partition-simple.tex) | [Theorem 6.1](partition-simple.tex#L794) gives a weighted characteristic factor for the second leg. [Proposition 6.2](partition-simple.tex#L820) uses a second point in the same fibre to cancel the unknown phases. |
| **Hexagon paper** | [Hexagon 2612.11841v2](https://hexagonmath.org/2612.11841v2) · [posted PDF](https://hexagonmath.org/pdf/2612.11841v2) | The original finite-colour argument uses a finite obstruction. The [57-page repository revision](Pythagorean.pdf) · [TeX](Pythagorean.tex) includes [two clarifications](research-record/hexagon-v2.md) in §§11 and 18. |
| **Three colours** | [24-page PDF](three-simple.pdf) · [single TeX file](three-simple.tex) | [§7](three-simple.tex#L992) gives the equality case of the pair estimates. [Theorem 9.1](three-simple.tex#L1276) and [§12](three-simple.tex#L1883) give a shorter route through the conditional colour functions. |

**Lean formalization.** On this branch, [the Lean project](lean/README.md) gives a conditional proof for every finite number of colours. [The Frantzikinakis–Host development](lean/Pythagorean/FrantzikinakisHost.lean) supplies the multiplicative structure theorem from [a rank-one inverse hypothesis on additive prime cycles](lean/Pythagorean/HKInverse.lean). That hypothesis remains unproved in Lean. The $U^2$ cases are unconditional. The [standalone check](lean/CheckFH.lean) covers both the two-part decomposition on arbitrary cycles and the three-part decomposition with [parameters fixed across lengths](lean/fixed-parameters.md). See [the proof guide](lean/host-kra-route.md) and [the final implication](lean/Pythagorean/FHConclusion.lean).

For a **prescribed set** of measure $a$, the [companion draft](inverse-colours.pdf) gives the sharp weighted bound $\max(3a-1,0)^2/4$ in [Theorem 20.1](inverse-colours.tex#L5000). The threshold $1/3$ matters. An arc of length $1/3$ in the square-dilation example in §1 of the simplified proof avoids every triple. The same companion treats [rational scalings of one leg](inverse-colours.tex#L5624).

## 2. Multiplicative density regularity for square coefficients

**[82-page PDF](square-density.pdf) · [single TeX file](square-density.tex)**

For positive integers $a,b,c$ with $a^2+b^2=c^2$, [Corollary 1.2](square-density.tex#L114) asserts that every set of positive upper multiplicative density contains pairwise distinct positive integers satisfying

$$
a^2x^2+b^2y^2=c^2z^2.
$$

For example, the family includes $9x^2+16y^2=25z^2$. [Theorem 1.1](square-density.tex#L93) gives recurrence in arbitrary multiplicative actions. The proof uses the [affine inverse theorem](square-density.tex#L5951), an [energy increment](square-density.tex#L6054) and an [arithmetic progression on a torus](square-density.tex#L7062).

**Three squares in arithmetic progression** remain open here for sets of arbitrary positive multiplicative density. The equation $x^2+y^2=2z^2$ falls outside this family. See the [two-norm inverse result at near-perfect correlation](norm-ratios.pdf) and [other partial results](squares.pdf).

## Manuscripts and research record

The three simplified papers use the Hexagon layout. Each PDF builds from its own TeX file with a standard TeX Live installation. From the root run `make partition-simple.pdf three-simple.pdf square-density.pdf`. The [edition guide](research-record/editions/README.md) maps the section numbers in earlier reviews to the formatted papers.

- [Review reports](research-record/reviews.md) · [work log](work-log.md) · [timeline by contributor](research-record/timeline.md)
- [Conversation transcript](research-record/chat/transcript.txt) · [structured copy](research-record/chat/messages.jsonl) · [original prompt](research-record/prompt.txt)
- [Dated notes and programs](research-record/README.md) · [inventory of local working files](research-record/supplement/README.md) · [Tao reading transcripts](transcripts/rokhlin)
- [Full research catalogue](research-catalogue.md) · [earlier finite-colour proof](finite-colours.pdf) · [earlier three-colour proof](three-colours.pdf) · [cumulative notebook](pythagorean-triples.pdf)
