import Pythagorean.LocalWeights

/-!
# Variation of finite products inside the closed unit disk
-/

noncomputable section

namespace Pythagorean.Residues

open Finset Filter
open scoped Classical Topology

variable {I ι : Type} {P : Filter ι}

theorem prod_unit (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hf _)

theorem prod_delta (s : Finset I) {f g : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ 1)
    (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have he (a b c d : ℂ) : a*b-c*d = (a-c)*b+c*(b-d) := by ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (prod_unit s hf)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih

theorem prod_limit (s : Finset I) {f g : ι → I → ℂ} (hf : ∀ k i, ‖f k i‖ ≤ 1)
    (hg : ∀ k i, ‖g k i‖ ≤ 1)
    (h : ∀ i, Tendsto (fun k => f k i - g k i) P (𝓝 0)) :
    Tendsto (fun k => (∏ i ∈ s, f k i) - ∏ i ∈ s, g k i) P (𝓝 0) := by
  have ht := tendsto_finsetSum s fun i _ => (h i).norm
  simp only [norm_zero,sum_const_zero] at ht
  exact squeeze_zero_norm (fun k => prod_delta s (hf k) (hg k)) ht

end Pythagorean.Residues

