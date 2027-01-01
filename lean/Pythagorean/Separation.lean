import Pythagorean.Least

/-! # The enlargement test for the ordinary family -/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set MeasurableSpace

variable {X Ω : Type} {W : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace Ω]
  {μ : Measure X} {ρ : Measure Ω} {S : Action μ} {π : Ω → X}
  {H : Set (Ω → ℝ)} {w : ℕ → Weights}

theorem separated_least [IsProbabilityMeasure μ] (hp : Measurable π)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0)
    (hg : ∀ W ∈ admissible S ρ π H, ∀ A, Approximable (m := m) S w W A →
      ∀ g ∈ H, (∫ t in π ⁻¹' A, g t ∂ρ) = 0) :
    Separated ρ π H (least S w) :=
  Family.separated_least (w := ordinaryFamily w) hp hh hg

end Pythagorean.Relative
