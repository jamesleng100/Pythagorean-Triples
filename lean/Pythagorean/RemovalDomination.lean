import Pythagorean.RemovalLoss

/-!
# Marginal comparisons on an algebra suffice
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace
open scoped symmDiff

variable {Ω : Type} [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem discrepancy (μ : Measure Ω) [IsFiniteMeasure μ] (A B V : Set Ω) :
    |μ.real (A ∩ V) - μ.real (B ∩ V)| ≤ μ.real (B ∆ A) := by
  have h₁ : A ∩ V ⊆ (B ∩ V) ∪ (B ∆ A) := by
    rintro x ⟨ha,hv⟩
    by_cases hb : x ∈ B
    · exact Or.inl ⟨hb,hv⟩
    exact Or.inr (Or.inr ⟨ha,hb⟩)
  have h₂ : B ∩ V ⊆ (A ∩ V) ∪ (B ∆ A) := by
    rintro x ⟨hb,hv⟩
    by_cases ha : x ∈ A
    · exact Or.inl ⟨ha,hv⟩
    exact Or.inr (Or.inl ⟨hb,ha⟩)
  have hx := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
  have hy := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

theorem domination {S : Set (Set Ω)} {K : ℝ} (hs : IsSetAlgebra S)
    (hm : generateFrom S ≤ m) (hk : 0 ≤ K) (h : ∀ B ∈ S, ν.real B ≤ K * μ.real B) :
    Dominates μ ν K (generateFrom S) := by
  intro A ha
  by_contra! ht
  let ε := (ν.real A - K * μ.real A) / (K+1)
  have he : 0 < ε := div_pos (sub_pos.mpr ht) (by positivity)
  obtain ⟨B,hb,hε⟩ := approximate (μ+ν) hs hm ha he
  rw [measureReal_add_apply] at hε
  have h₁ := discrepancy μ A B univ
  have h₂ := discrepancy ν A B univ
  rw [inter_univ,inter_univ,abs_le] at h₁ h₂
  have hμ : μ.real B ≤ μ.real A + ε := by
    linarith [show 0 ≤ ν.real (B ∆ A) from measureReal_nonneg]
  have hν : ν.real A < ν.real B + ε := by
    linarith [show 0 ≤ μ.real (B ∆ A) from measureReal_nonneg]
  have he' : ε * (K+1) = ν.real A - K * μ.real A := div_mul_cancel₀ _ (by positivity)
  linarith [h B hb,mul_le_mul_of_nonneg_left hμ hk]

end Pythagorean.Removal

