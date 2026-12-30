# Manuscript editions

The top-level papers use the 11-point A4 AMS article layout of [Hexagon 2612.11841v2](https://hexagonmath.org/2612.11841v2), communicated by James Leng. They use its title and credit arrangement, theorem styles, right-hand equation numbers, contents, AI use section and running heads. The [posted article](https://hexagonmath.org/pdf/2612.11841v2) and [repository revision](../../Pythagorean.pdf) are separate from these new drafts.

| Topic | Copy used in the internal checks | Formatted manuscript |
| --- | --- | --- |
| Finite colours | [48 pages](partition-simple.pdf) · [TeX](partition-simple.tex) | [50 pages](../../partition-simple.pdf) · [TeX](../../partition-simple.tex) |
| Three colours | [24 pages](three-simple.pdf) · [TeX](three-simple.tex) | [24 pages](../../three-simple.pdf) · [TeX](../../three-simple.tex) |
| Density for square coefficients | [78 pages](square-density.pdf) · [TeX](square-density.tex) | [82 pages](../../square-density.pdf) · [TeX](../../square-density.tex) |

## Reading the review reports

For finite colours and density, §1 is still the introduction. A new §2 on provenance shifts each later section up by one. The proof text from the section on arbitrary multiplicative actions through the bibliography is unchanged in each case.

| Result | Earlier number | Formatted number and page |
| --- | --- | --- |
| Weighted characteristic factor | Theorem 5.1 | Theorem 6.1, p. 9 |
| Single reference point | Proposition 5.2 | Proposition 6.2, p. 10 |
| Representation on an extension | Theorem 7.1 | Theorem 8.1, p. 13 |
| Finite-orbit kernel | Theorem 18.1 | Theorem 19.1, p. 47 |
| Finite-colour conclusion | §20 | §21, p. 49 |
| Affine inverse theorem for density | Theorem 30.1 | Theorem 31.1, p. 66 |
| Energy increment | Proposition 31.1 | Proposition 32.1, p. 67 |
| Modes at increasing cutoffs | Theorem 39.1 | Theorem 40.1, p. 78 |

The three-colour manuscript has its own numbering. [Report 365](../2026-12-30/verification/365-three-simple.md) covers the assembly before two notation clarifications, a closing sentence edit and the final title layout. Section 4 resets the brackets for integer intervals. Section 12 specifies the law of the base before using it.

## How the three-colour proof was assembled

Sections 4–6 use the simplified mixed estimate, independent prime blocks and least factor. The separated-pair estimates allow all the templates needed for the four rotations. Section 7 treats a single weighted joining with zero monochromatic probability. It transfers the two-colour pattern on a triple to ordinary limits using their pair laws. Section 9 treats several templates at once. This simultaneous statement is needed because a shared position must carry the same group of labels in several triples. Sections 10–12 incorporate the three-colour argument from the earlier [37-page draft](../../three-colours.pdf). The parameter-box theorem, finitary height estimates and arithmetic for arbitrary colours are unnecessary in this version.

The editorial scripts [format_papers.py](format_papers.py) and [three_body.py](three_body.py) preserve how these editions were assembled. Compilation of each final paper requires only its own source. See the [review index](../reviews.md) for the limits of each internal check.
