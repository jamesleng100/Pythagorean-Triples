import Pythagorean.FaceMatroid

/-!
# Projecting coefficients after clearing denominators
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E : Type} [Field E] {A H L : Subfield E} {x : E}

theorem project_adjoin (φ : E →+ E) (hl : L ≤ A)
    (hp : ∀ a ∈ A, ∀ t, φ (a*t) = a*φ t) (hh : ∀ y ∈ H, φ y ∈ L)
    (hx : x ∈ Algebra.adjoin L (H : Set E)) : φ x ∈ L := by
  let Good := fun t => ∀ y ∈ H, φ (y*t) ∈ L
  have ht : ∀ t, Good t → Good (x*t) := by
    refine Algebra.adjoin_induction (p := fun a _ => ∀ t, Good t → Good (a*t))
      ?_ ?_ ?_ ?_ hx
    · intro a ha t ht y hy
      rw [← mul_assoc]
      exact ht _ (H.mul_mem hy ha)
    · intro a t ht y hy
      rw [mul_left_comm]
      change φ ((a:E)*(y*t)) ∈ L
      rw [hp _ (hl a.property)]
      exact L.mul_mem a.property (ht y hy)
    · intro a b _ _ ha hb t ht y hy
      rw [add_mul,mul_add,map_add]
      exact L.add_mem (ha t ht y hy) (hb t ht y hy)
    intro a b _ _ ha hb t ht
    rw [mul_assoc]
    exact ha _ (hb _ ht)
  simpa using ht 1 (fun y hy => by simpa using hh y hy) 1 H.one_mem

theorem denominator {Y : Set E} (hx : x ∈ hull L Y) :
    ∃ d ∈ Algebra.adjoin L Y, d ≠ (0:E) ∧ d*x ∈ Algebra.adjoin L Y := by
  by_cases he : x = 0
  · exact ⟨1,one_mem _,one_ne_zero,by simp [he]⟩
  obtain ⟨r,hr,s,hs,h⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin L Y from hx)
  have hn : s ≠ 0 := fun h' => he (by rw [h,h',div_zero])
  exact ⟨s,hs,hn,by rw [h,mul_div_cancel₀ _ hn]; exact hr⟩

theorem common_denominator {Y : Set E} (c : ℕ → E) (hc : ∀ j, c j ∈ hull L Y) (n : ℕ) :
    ∃ d ∈ Algebra.adjoin L Y, d ≠ (0:E) ∧ ∀ j < n, d*c j ∈ Algebra.adjoin L Y := by
  induction n with
  | zero => exact ⟨1,one_mem _,one_ne_zero,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨e,he,he',ht⟩ := ih
    obtain ⟨d,hd,hd',hw⟩ := denominator (hc n)
    refine ⟨d*e,mul_mem hd he,mul_ne_zero hd' he',fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
    · rw [mul_assoc]
      exact mul_mem hd (ht j h)
    rw [mul_comm d,mul_assoc]
    exact mul_mem he hw

end Pythagorean.Faces

