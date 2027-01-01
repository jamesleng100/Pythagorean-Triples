import Pythagorean.LawOrthogonal

/-!
# Orthogonality to relatively approximable events
-/

noncomputable section

namespace Pythagorean.Relative

open Set MeasureTheory Filter
open scoped symmDiff Topology

variable {Ω X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {μ : Measure X} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {π : Ω → X} {S : Action μ} {T : Action ρ} {g : Ω → ℝ} {w : ℕ → Weights}

def translates (T : Action ρ) (g : Ω → ℝ) (p : Param) := g ∘ T.T (legRatio p)

def MixingTest (T : Action ρ) (w : ℕ → Weights) (g : Ω → ℝ) : Prop :=
  Integrable g ρ ∧ (∃ L : ℝ, 0 < L ∧ ∀ᵐ x ∂ρ, |g x| ≤ L) ∧
  Tendsto (fun N => energy ρ (translates T g) (w N)) atTop (𝓝 0)

theorem Approximable.orthogonal {A : Set X} (ha : Approximable S w W A) (hW : W ≤ m)
    (hp : MeasurePreserving π ρ μ)
    (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x))
    (hg : MixingTest T w g) (h : Uncorrelated ρ π (translates T g) W) :
    (∫ x in π ⁻¹' A, g x ∂ρ) = 0 :=
  Family.Approximable.orthogonal (w := ordinaryFamily w) ha hW hp he hg h

end Pythagorean.Relative
