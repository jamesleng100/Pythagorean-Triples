import Pythagorean.RemovalApproximation

/-!
# A freezing inequality implies the projection identity

An internal test is replaced by a test in the lower algebra, chosen
separately for each finite approximation of the conditional expectation.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Set (Set Ω)} {U V : Set Ω}

def score (μ : Measure Ω) (U : Set Ω) (t : Finset ℝ) (A : ℝ → Set Ω) (V : Set Ω) :=
  μ.real (U ∩ V) - ∑ r ∈ t, r * μ.real (A r ∩ V)

theorem freeze_identity (hh : IsSetAlgebra H) (hm : generateFrom H ≤ m) (hu : MeasurableSet U)
    (h : ∀ (t : Finset ℝ) (A : ℝ → Set Ω), (∀ r, A r ∈ H) →
      ∃ C ∈ H, |score μ U t A V| ≤ |score μ U t A C|) :
    (∫ x in V, chance μ (generateFrom H) U x ∂μ) = μ.real (U ∩ V) := by
  let p := chance μ (generateFrom H) U
  let a := ∫ x in V, p x ∂μ
  let b := μ.real (U ∩ V)
  change a = b
  by_contra hn
  have he : 0 < |a - b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨t,A,ha,h₁⟩ := algebra_tests hh hm (show Integrable p μ from integrable_condExp)
    stronglyMeasurable_condExp he
  obtain ⟨C,hc,h₂⟩ := h t A ha
  have h₃ := h₁ C
  have hp : (∫ x in C, p x ∂μ) = μ.real (U ∩ C) :=
    chance_integral μ hm hu (measurableSet_generateFrom hc)
  rw [hp] at h₃
  have h₄ : |b - ∑ r ∈ t, r * μ.real (A r ∩ V)| < |a-b|/2 := h₂.trans_lt h₃
  rw [abs_sub_comm] at h₄
  exact (lt_irrefl |a-b|) ((abs_sub_le a _ b).trans_lt
    ((add_lt_add (h₁ V) h₄).trans_eq (add_halves _)))

end Pythagorean.Removal

