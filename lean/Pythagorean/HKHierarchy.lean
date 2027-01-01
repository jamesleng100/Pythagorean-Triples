import Pythagorean.HKRank

/-!
# The lower algebras and the dichotomy for an individual phase
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {p q : S.Ph}

theorem ladder (hi : Inverse) (h : Detect S d) : Detect S (d+1) := by
  intro f hf hn
  by_cases hz : Null (d+1) f
  · exact hi S (d+1) (Nat.succ_pos _) _ hf hz hn
  obtain ⟨p,hp,he⟩ := h _ hf hz
  exact ⟨p,hp.next,he⟩

theorem tower (hi : Inverse) (h : Detect S 0) (d : ℕ) : Algebra S d ∧ Detect S d := by
  induction d with
  | zero => exact ⟨algebra_zero,h⟩
  | succ n ih => exact ⟨lift_one ih.1 ih.2,ladder hi ih.2⟩

theorem Lower.mul (hp : Lower d p) (hq : Lower d q) (ha : Algebra S d) : Lower d (p*q) :=
  ((ha _ hp).mul (ha _ hq)).lower

theorem Character.mul (hp : Character d p) (hq : Character d q) (ha : Algebra S d) :
    Character d (p*q) := by
  intro t
  have he : delta t (p*q) = delta t p * delta t q := by
    funext i x
    simp only [delta,Pi.mul_apply]
    exact (div_mul_div_comm _ _ _ _).symm
  rw [he]
  exact (hp t).mul (hq t) ha

theorem Character.inv (hp : Character d p) : Character d p⁻¹ := by
  intro t
  have he : delta t (p⁻¹) = (delta t p)⁻¹ := by
    funext i x
    simp only [delta,Pi.inv_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ac_rfl
  rw [he]
  exact (hp t).inv

theorem Character.low_or_null (hp : Character (d+1) p) (ht : ∀ n, Algebra S n ∧ Detect S n) :
    Lower (d+1) p ∨ Null (d+1) (val p) := by
  by_cases hn : Null (d+1) (val p)
  · exact Or.inr hn
  left
  obtain ⟨q,hq,hm⟩ := (ht d).2 _ (disk_val p) hn
  rw [← val_mul] at hm
  have hq' := (stable_char (ht d).1 hq).lower
  have hl := (hp.mul hq.next (ht _).1).of_signal hm
  simpa only [mul_inv_cancel_right] using hl.mul hq'.inv (ht _).1

end Pythagorean.Cube.Scale

