import Pythagorean.SparseUnion
import Pythagorean.Pretence

/-!
# Reinstating the exceptional primes in the discrepancy sum
-/

noncomputable section

namespace Pythagorean.Signal

open Concentration Finset Sieve
open scoped Classical

variable {B : Set ℕ}

theorem sparse_sum (h : Sparse B) :
    ∃ C : ℝ, ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∈ B) → ∑ p ∈ s, 1/(p:ℝ) ≤ C := by
  obtain ⟨Y,hY⟩ := h 1 zero_lt_one
  refine ⟨(∑ p ∈ range (Y+1), 1/(p:ℝ))+1,?_⟩
  intro s hs
  rw [← sum_filter_add_sum_filter_not s (· ≤ Y)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) ?_
  · exact fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  exact (hY _ (fun p hp =>
    ⟨(hs p (mem_filter.mp hp).1).1,(hs p (mem_filter.mp hp).1).2,
      lt_of_not_ge (mem_filter.mp hp).2⟩)).le

theorem summable_outside (h : Sparse B) (χ : D →* Circle) {M : ℝ}
    (hh : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∉ B) →
      ∑ p ∈ s, ‖(χ (posNat p):ℂ)-1‖^2 / (p:ℝ) ≤ M) : SmallDiscrepancy χ := by
  obtain ⟨C,hC⟩ := sparse_sum h
  let f := fun p : ℕ => ‖(χ (posNat p):ℂ)-1‖^2 / (p:ℝ)
  refine summable_of_sum_le (c := M+4*C) (fun _ => by positivity) ?_
  intro t
  let s := t.image (@Subtype.val ℕ Nat.Prime)
  have hs : ∀ p ∈ s, Nat.Prime p := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact x.property
  have he : ∑ p ∈ s, f p = ∑ p ∈ t, f p.val := sum_image Subtype.val_injective.injOn
  change ∑ p ∈ t, f p.val ≤ _
  rw [← he,← sum_filter_add_sum_filter_not s (· ∈ B),add_comm M]
  have hg := hh (s.filter (fun p => ¬p ∈ B))
    (fun p hp => ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hb := hC (s.filter (· ∈ B)) (fun p hp =>
    ⟨hs p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  refine add_le_add ?_ hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  have hl : ‖(χ (posNat p):ℂ)-1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [Circle.norm_coe,norm_one]; norm_num)
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (by norm_num)) (Nat.cast_nonneg _)

end Pythagorean.Signal

