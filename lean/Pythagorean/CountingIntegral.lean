import Pythagorean.CountingSlice

/-!
# Integrating one section at a time
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

namespace Enumeration
open scoped Function

variable {μ : Measure X} {ν : Measure Y}

theorem transfer_integral {π : X → Y} (h : MeasurePreserving π μ ν) {f : Y → ℂ}
    (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (π x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← h.map_eq] at hf ⊢
  exact (integral_map h.measurable.aemeasurable hf).symm

variable (b : Enumeration X I)

theorem disjoint : Pairwise (Disjoint on b.front) := by
  intro n m hn
  exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
    hn (b.unique h₁.1 h₂.1 (h₁.2.trans h₂.2.symm))

theorem split_integral (h : ∀ᵐ x ∂μ, b.Full x) {f : X × I → ℂ} (hf : Integrable f (b.lift μ)) :
    (∫ p, f p ∂b.lift μ) = ∑' n, ∫ x in b.domain n, f (b.graph n x) ∂μ := by
  have he : (⋃ n, b.front n) =ᵐ[b.lift μ] univ := by
    filter_upwards [b.covered μ] with p hp
    exact propext (iff_of_true hp trivial)
  rw [← setIntegral_univ,← setIntegral_congr_set he,integral_iUnion b.front_meas b.disjoint hf.integrableOn]
  exact tsum_congr fun n => (transfer_integral (b.front_preserving h n)
    hf.integrableOn.aestronglyMeasurable).symm

theorem integrate_sections (h : ∀ᵐ x ∂μ, b.Full x) {f g : X × I → ℂ}
    (hf : Integrable f (b.lift μ)) (hg : Integrable g (b.lift μ))
    (he : ∀ n, (∫ x in b.domain n, f (b.graph n x) ∂μ) =
      ∫ x in b.domain n, g (b.graph n x) ∂μ) :
    (∫ p, f p ∂b.lift μ) = ∫ p, g p ∂b.lift μ := by
  rw [b.split_integral h hf,b.split_integral h hg]
  exact tsum_congr he

end Enumeration
end Pythagorean

