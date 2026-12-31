import Pythagorean.ProjectiveCases

/-!
# The conditional partition theorem after eliminating projective inputs

The estimates on weights, the two commuting field problems and the
ergodic representation theorem are explicit hypotheses.
-/

noncomputable section

namespace Pythagorean

open Labels Recovery

theorem partitionRegular_of_quotients {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
    {w : ℕ → Weights} (ht : RespectsTriangles u P) (hp : PairProperty u P)
    (ha : AtomProblem u P) (hd : DiffuseQuotients u P) (hu : UniformQuotients u P)
    (h₁ : PrimeFieldProblem u P) (h₂ : RationalFieldProblem u P)
    (hr : RepresentationProblem w u P) : PartitionRegular :=
  partitionRegular_of_fields ht hp ha (ProjectivePrime.of_quotients hd hu)
    (ProjectiveRational.of_quotients hd hu) h₁ h₂ hr

end Pythagorean
