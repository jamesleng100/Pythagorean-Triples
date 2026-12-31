import Pythagorean.RigidityDiffuse
import Pythagorean.QuotientCriterion
import Pythagorean.RotationTest
import Pythagorean.RotationFinite
import Pythagorean.DefectAtoms

/-!
# The partition criterion with a prime-order exceptional spectrum
-/

noncomputable section

namespace Pythagorean

open Set Labels Recovery

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {w : ℕ → Weights}

theorem CompactTest.infinite_quotient {G : Type} [CommGroup G] [Infinite G]
    (η : D →* G) (hη : Function.Surjective η) (r : Param → D) (h : CompactTest u P r)
    (a : G) : Rare u P {p | η (r p) = a} := by
  by_contra he
  have hf := h.hom_atom η a he
  rw [hη.range_eq] at hf
  have : Finite G := finite_univ_iff.mp hf
  exact not_finite G

theorem partitionRegular_of_rigidity (ht : RespectsTriangles u P) (hp : PairProperty u P)
    (hs : RigidSecond u P) (h₁ : PrimeFieldProblem u P) (h₂ : RationalFieldProblem u P)
    (hr : RepresentationProblem w u P) : PartitionRegular := by
  have h : RotationTest u P := hr.rotation
  have hd : SecondDiffuse u P := hs.diffuse
  exact partitionRegular_of_quotients ht hp h.atoms
    (hd.quotients h CompactTest.infinite_quotient) h.finite h₁ h₂ hr

end Pythagorean
