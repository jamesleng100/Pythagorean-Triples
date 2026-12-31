import Pythagorean.FiniteMean

/-!
# Roots of a square at an odd prime square
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset
open scoped Classical

variable {p : ℕ}

def red (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) _

theorem red_eq [NeZero p] (x : ZMod (p^2)) :
    red p x = (x.val : ZMod p) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x,map_natCast]

theorem red_unit [Fact p.Prime] {x : ZMod (p^2)} (h : red p x ≠ 0) : IsUnit x := by
  rw [red_eq,Ne,ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
  exact (Fact.out : p.Prime).coprime_pow_of_not_dvd h

theorem cancel_unit {R : Type} [CommRing R] {a b : R} (ha : IsUnit a) (h : a*b=0) : b = 0 := by
  obtain ⟨u,rfl⟩ := ha
  have hh := congrArg (fun x => (↑u⁻¹:R) * x) h
  simpa [← mul_assoc] using hh

theorem same_square [Fact p.Prime] (hp : 2 < p) {x y : ZMod (p^2)}
    (hx : red p x ≠ 0) (h : x^2 = y^2) : x = y ∨ x = -y := by
  have hz : (x+y)*(x-y) = 0 := by rw [← sq_sub_sq,h,sub_self]
  have h₂ : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  by_cases ha : red p (x+y) = 0
  · have hh : red p (x-y) ≠ 0 := by
      intro hb
      have ht : red p (x+y) + red p (x-y) = (2:ZMod p) * red p x := by
        rw [map_add,map_sub]
        ring
      rw [ha,hb,zero_add] at ht
      exact mul_ne_zero h₂ hx ht.symm
    exact Or.inr (eq_neg_iff_add_eq_zero.mpr (cancel_unit (red_unit hh) ((mul_comm _ _).trans hz)))
  · exact Or.inl (sub_eq_zero.mp (cancel_unit (red_unit ha) hz))

theorem reduction_kernel [Fact p.Prime] :
    avg (fun x : ZMod (p^2) => flag (red p x = 0)) ≤ 1 / (p:ℝ) := by
  have hp := (Fact.out : p.Prime).pos
  let b (x : ZMod (p^2)) : Fin p :=
    ⟨x.val / p,(Nat.div_lt_iff_lt_mul hp).mpr (by rw [← sq]; exact x.val_lt)⟩
  let ker (P : ZMod (p^2) → Prop) := univ.filter P
  have hmem (P : ZMod (p^2) → Prop) {x} (h : x ∈ ker P) : P x := (mem_filter.mp h).2
  let s := ker fun x => red p x = 0
  have hi : Set.InjOn b (s : Set (ZMod (p^2))) := by
    intro x hx y hy he
    have h₁ : p ∣ x.val := (ZMod.natCast_eq_zero_iff _ _).mp
      ((red_eq x).symm.trans (hmem _ hx))
    have h₂ : p ∣ y.val := (ZMod.natCast_eq_zero_iff _ _).mp
      ((red_eq y).symm.trans (hmem _ hy))
    have hh : x.val / p = y.val / p := congrArg Fin.val he
    have heq := congrArg (p * ·) hh
    rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at heq
    exact ZMod.val_injective _ heq
  have hc : s.card ≤ p := by
    have hh := card_le_univ (s.image b)
    rwa [card_image_of_injOn hi,Fintype.card_fin] at hh
  rw [avg_flag,ZMod.card,Nat.cast_pow]
  change (s.card:ℝ) / (p:ℝ)^2 ≤ _
  have hr : (s.card:ℝ) ≤ p := by exact_mod_cast hc
  field_simp
  exact hr

end Pythagorean.Concentration
