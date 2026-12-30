# Lean formalization work log

All times are UTC. Each checked milestone links to a build of this branch.
This log separates accepted theorems from attempts and unresolved steps.

## 2026-12-30

- **20:59–21:09.** Set up Lean and Mathlib v4.33.0, the Lake lockfile and a read-only build job. The [first successful check](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52839848544) covered the arithmetic identity, scaling and the one-colour theorem. The full finite-colour goal was stated as a proposition.
- **21:09–21:19.** Developed the compact rational shift and the finite obstruction argument. For the reverse direction use the parameters `(z+y,x)` for a given solution `(x,y,z)`. Drafted the common invariant measure proof by weak limits of averages, then the ergodic reduction via an extreme point. Work on verification continues.
- **21:20.** [Verified through the correspondence principle](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52841835183). This includes a proof of simultaneous invariance for a commuting family, both directions of the recurrence equivalence and the uniform finite list bound. All fifteen declarations in the axiom report use only the standard Lean foundations.
- **21:20–21:39.** Added the ergodic reduction by extremality, the rectangular support argument for closed phase identities, the selection of a positive reference event, and the conditional-moment and error estimates. Individual modules through `BlockEnergy` and `ErgodicCorrespondence` compiled during the [integration build](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52844916242). That job also found errors in two other files. A cache transfer interrupted one earlier build, so the workflow now retries the Mathlib cache download once.
- **21:39.** Began the fixed-factor approximation, ordered phase lists and convergence of weighted joinings. The structural criterion is explicitly conditional.
- **21:39–21:49.** Compiled the finite-shape averages and weak limit construction, convergence on boxes and on integrable one-coordinate tests, the conditional energy calculation and the positive diagonal implication. Added the power law for synchronized finite lists.
- **21:49–21:55.** The [module build](https://github.com/jamesleng100/Pythagorean-Triples/actions/runs/52847017057) compiled `Models` and `Mixing`. The main implication is `WeightedModelTheorem → PartitionRegular`. Its premise has not been established. The same run reported integration errors in subsequent modules. Began the transfer through relative extensions and the audit of all imported theorem declarations.
