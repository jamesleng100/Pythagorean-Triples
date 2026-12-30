# Lean formalization work log

All times are UTC. Each checked milestone links to a build of this branch.
This log separates accepted theorems from attempts and unresolved steps.

## 2026-12-30

- **20:59–21:09.** Set up Lean and Mathlib v4.33.0, the Lake lockfile and a read-only build job. The [first successful check](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52839848544) covered the arithmetic identity, scaling and the one-colour theorem. The full finite-colour goal was stated as a proposition.
- **21:09–21:19.** Developed the compact rational shift and the finite obstruction argument. For the reverse direction use the parameters `(z+y,x)` for a given solution `(x,y,z)`. Drafted the common invariant measure proof by weak limits of averages, then the ergodic reduction via an extreme point. Work on verification continues.
- **21:20.** [Verified through the correspondence principle](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52841835183). This includes a proof of simultaneous invariance for a commuting family, both directions of the recurrence equivalence and the uniform finite list bound. All fifteen declarations in the axiom report use only the standard Lean foundations.
