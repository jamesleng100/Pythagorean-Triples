import Pythagorean.RemovalDomination
import Pythagorean.RemovalSimple

/-!
# Approximating restricted integrals on the generating algebra

The same error estimate works for all sets of integration.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace
open scoped symmDiff

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H : Set (Set Ω)} {ε : ℝ}

theorem algebra_sum (μ : Measure Ω) [IsFiniteMeasure μ] (hh : IsSetAlgebra H)
    (hm : generateFrom H ≤ m) (t : Finset ℝ) {A : ℝ → Set Ω}
    (ha : ∀ r, MeasurableSet[generateFrom H] (A r)) (he : 0 < ε) :
    ∃ B : ℝ → Set Ω, (∀ r, B r ∈ H) ∧ ∀ V : Set Ω,
      |(∑ r ∈ t, r * μ.real (A r ∩ V)) - ∑ r ∈ t, r * μ.real (B r ∩ V)| < ε := by
  let δ := ε / ((t.card : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose B hb hh' using fun r => approximate μ hh hm (ha r)
    (show 0 < δ / (|r|+1) by positivity)
  refine ⟨B,hb,fun V => ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
    (lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => δ) ?_) ?_)
  · intro r _
    rw [← mul_sub,abs_mul]
    have h₁ := (discrepancy μ (A r) (B r) V).trans_lt (hh' r)
    have h₂ := (lt_div_iff₀ (by positivity)).mp h₁
    nlinarith [abs_nonneg (μ.real (A r ∩ V) - μ.real (B r ∩ V))]
  rw [Finset.sum_const,nsmul_eq_mul]
  have he' : δ * ((t.card : ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem algebra_tests (hh : IsSetAlgebra H) (hm : generateFrom H ≤ m)
    {f : Ω → ℝ} (hf : Integrable f μ) (h : StronglyMeasurable[generateFrom H] f)
    (he : 0 < ε) :
    ∃ (t : Finset ℝ) (B : ℝ → Set Ω), (∀ r, B r ∈ H) ∧
      ∀ V : Set Ω, |(∫ x in V, f x ∂μ) - ∑ r ∈ t, r * μ.real (B r ∩ V)| < ε := by
  have he' := half_pos he
  obtain ⟨t,A,ha,h₁⟩ := simple_tests hm hf h he'
  obtain ⟨B,hb,h₂⟩ := algebra_sum μ hh hm t ha he'
  refine ⟨t,B,hb,fun V => ?_⟩
  exact (abs_sub_le _ (∑ r ∈ t, r * μ.real (A r ∩ V)) _).trans_lt
    ((add_lt_add (h₁ V) (h₂ V)).trans_eq (add_halves ε))

end Pythagorean.Removal

