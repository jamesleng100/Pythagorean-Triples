import Pythagorean.Pointwise
import Pythagorean.PairProjection
import Pythagorean.RotationCriterion

/-!
# The pair and quotient inputs from a single scalar dichotomy
-/

noncomputable section

namespace Pythagorean

open Filter Labels Recovery Spectrum Successive

theorem partitionRegular_of_dichotomy {ι : Type} {u : ι → Weights} {F : Filter ι}
    {P : Ultrafilter ι} {w : ℕ → Weights} (hf : Fatou F) (hp : (P : Filter ι) ≤ F)
    (ht : RespectsTriangles u F) (hd : Dichotomy u F)
    (h₁ : PrimeFieldProblem u P) (h₂ : RationalFieldProblem u P)
    (hr : RepresentationProblem w u P) : PartitionRegular :=
  partitionRegular_of_rigidity (ht.mono hp) (hd.lift hf hp).pairs (hd.torsion hp).rigid h₁ h₂ hr

theorem partitionRegular_of_five {u : Five → Weights} {w : ℕ → Weights}
    {P : Ultrafilter Five} (hp : (P : Filter Five) ≤ five)
    (ht : ∀ l r k y, GridBound (fun n => u (l,r,k,y,n)) atTop)
    (hd : Dichotomy u five) (h₁ : PrimeFieldProblem u P) (h₂ : RationalFieldProblem u P)
    (hr : RepresentationProblem w u P) : PartitionRegular := by
  refine partitionRegular_of_dichotomy fatou_five hp ?_ hd h₁ h₂ hr
  exact RespectsTriangles.curry (Eventually.of_forall fun l =>
    RespectsTriangles.curry (Eventually.of_forall fun r =>
      RespectsTriangles.curry (Eventually.of_forall fun k =>
        RespectsTriangles.curry (Eventually.of_forall fun y => (ht l r k y).respects))))

end Pythagorean
