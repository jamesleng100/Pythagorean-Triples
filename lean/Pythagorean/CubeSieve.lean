import Pythagorean.FreezeCube
import Pythagorean.SignedSieve

/-!
# Divisibility variance in one coordinate of a box
-/

noncomputable section

namespace Pythagorean.Faces.SieveBox

open Finset Filter Function
open scoped Classical

variable {I : Type} [Fintype I]

def bound (I : Type) [Fintype I] (C : ℕ) := (2*(C:ℝ)+1)^Fintype.card I

theorem slice_sum (i : I) (C N : ℕ) (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ cube I C N, f (x i)) ≤
      (cube {j // j ≠ i} C N).card * (∑ z ∈ radius C N, f z) := by
  classical
  let R := {j // j ≠ i}
  let g : Tuple I → Tuple R × ℤ := fun x => (fun j => x j.val,x i)
  have hi : Injective g := by
    intro x y he
    funext j
    by_cases hj : j = i
    · subst j
      exact congrArg Prod.snd he
    exact congrFun (congrArg Prod.fst he) ⟨j,hj⟩
  have hh : (cube I C N).image g ⊆ cube R C N ×ˢ radius C N := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_cube.mpr fun j => mem_cube.mp hx j.val,
      mem_Icc.mpr (abs_le.mp (mem_cube.mp hx i))⟩
  have ht := sum_le_sum_of_subset_of_nonneg (f := fun x : Tuple R × ℤ => f x.2)
    hh (fun _ _ _ => hf _)
  rw [sum_image hi.injOn,sum_product] at ht
  simpa only [sum_const,nsmul_eq_mul] using ht

theorem cube_cost (i : I) {s : Finset ℕ} (hs : ∀ q ∈ s, Nat.Prime q)
    (hm : 0 < mass s) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, (∑ x ∈ cube I C N, fluctuation s (x i)) ≤
      2 * mass s * (bound I C * total I N) := by
  classical
  let R := {j // j ≠ i}
  have hc : Fintype.card I = Fintype.card R + 1 := by
    have he : Fintype.card R = Fintype.card I - 1 := by
      change Fintype.card {j // ¬ j = i} = _
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have hp := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    omega
  filter_upwards [signed_cost hs hm C] with N hn
  refine (slice_sum i C N (fluctuation s) (fun _ => sq_nonneg _)).trans ?_
  refine (mul_le_mul (cube_estimate R C N) hn (sum_nonneg fun _ _ => sq_nonneg _)
    (by have ht := total_pos R N; positivity)).trans_eq ?_
  unfold bound total
  rw [hc,pow_succ,pow_succ]
  ring

end Pythagorean.Faces.SieveBox

