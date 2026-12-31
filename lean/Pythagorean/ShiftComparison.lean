import Pythagorean.FiniteMean

/-!
# Comparing two finite experiments by an injection on successful outcomes
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Concentration Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem count_injection (E : X → Prop) (F : Y → Prop) (R : X → Y → Prop)
    (h : ∀ x, E x → ∃ y, F y ∧ R x y)
    (hi : ∀ x x' y, R x y → R x' y → x = x') :
    (univ.filter E).card ≤ (univ.filter F).card := by
  let S := univ.filter E
  let T := univ.filter F
  have ht (x : S) : ∃ y : T, R x.val y.val := by
    obtain ⟨y,hy,hr⟩ := h x.val (mem_filter.mp x.property).2
    exact ⟨⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩,hr⟩
  choose f hf using ht
  have hh : Function.Injective f := by
    intro x x' he
    exact Subtype.ext (hi _ _ _ (hf x) (by rw [he]; exact hf x'))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hh

theorem compare_averages [Nonempty X] [Nonempty Y]
    (E : X → Prop) (F : Y → Prop) (R : X → Y → Prop) {K : ℝ}
    (hc : (Fintype.card Y : ℝ) ≤ K * Fintype.card X)
    (h : ∀ x, E x → ∃ y, F y ∧ R x y)
    (hi : ∀ x x' y, R x y → R x' y → x = x') :
    avg (fun x => flag (E x)) ≤ K * avg (fun y => flag (F y)) := by
  have hh := count_injection E F R h hi
  rw [avg_flag,avg_flag,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (Nat.cast_le.mpr hh) hc (by positivity) (by positivity)).trans_eq
    (by ring)

theorem avg_first [Nonempty Y] (f : X → ℝ) :
    avg (fun p : X × Y => f p.1) = avg f := by
  rw [avg_prod]
  simp only [avg_const]

end Pythagorean.Faces.Shift

