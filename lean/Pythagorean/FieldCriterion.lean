import Pythagorean.FieldProblem
import Pythagorean.ProjectiveProblem

/-!
# The conditional criterion using the projective and prime field inputs
-/

noncomputable section

namespace Pythagorean

open Labels

theorem partitionRegular_of_fields {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
    {w : ℕ → Weights} (hu : RespectsTriangles u P) (hp : PairProperty u P)
    (ha : AtomProblem u P) (hv : ProjectivePrime u P) (hq : ProjectiveRational u P)
    (h₁ : PrimeFieldProblem u P) (h₂ : RationalFieldProblem u P)
    (hr : RepresentationProblem w u P) : PartitionRegular := by
  have ho : OperatorPrime u P := OperatorPrime.of_field h₁
  have hf : OperatorRational u P := OperatorRational.of_field ho h₂
  exact partitionRegular_of_operators hu hp ha hv hq ho hf hr

end Pythagorean
