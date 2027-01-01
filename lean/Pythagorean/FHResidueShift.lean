import Pythagorean.FHProgressions

/-!
# Moving one dilated progression back to the original prefix
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {q p r t b N X : ℕ} {A : ℝ} {v : ℕ → ℂ}

theorem reduce_cast {a d : ℕ} (hd : q ∣ p) (h : (a:ZMod p) = d) : (a:ZMod q) = d :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd hd)

theorem offset (hp : 0 < p) (hc : r.Coprime p) (t : ℕ) :
    ∃ b : ℕ, b < 2*p ∧ (↑(r*(b+1):ℕ) : ZMod p) = t := by
  have : NeZero p := ⟨hp.ne'⟩
  let y : ZMod p := (↑((ZMod.unitOfCoprime r hc)⁻¹) : ZMod p) * t
  have hy : (r:ZMod p) * y = t := by
    change (↑(ZMod.unitOfCoprime r hc) : ZMod p) * _ = _
    unfold y
    rw [← mul_assoc,Units.mul_inv,one_mul]
  refine ⟨y.val+p-1,by have := ZMod.val_lt y; omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y.val+p),Nat.cast_mul,Nat.cast_add,
    ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,hy]

/-- A residue t in the r-block corresponds to the shift b in the sampled
sequence. The two arguments differ by at most 2r steps of size p. -/
theorem comparison_row (hp : 0 < p) (ha : 0 ≤ A) (hv : Slow N p A v)
    (hd : q ∣ p) (ht : t ≤ r) (hb : b < 2*p)
    (he : (↑(r*(b+1):ℕ) : ZMod p) = t)
    {w W : ZMod q → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1) (hW : ∀ x, W (r*x) = w x)
    {d : ℕ} (hd' : 0 < d) :
    ‖v (r*(d-1)+t) * W (↑(r*(d-1)+t:ℕ)) -
      v (r*(d+b)) * w (↑(d+b:ℕ))‖ * N ≤ (↑(2*r:ℕ):ℝ) * A := by
  have h₁ : r*(d+b) = r*(d-1)+r*(b+1) := by rw [← Nat.mul_add]; congr 1; omega
  have h₂ : r*(d-1)+t ≤ r*(d+b) := by
    rw [h₁]
    exact add_le_add le_rfl (ht.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have h₃ : r*(d+b) ≤ r*(d-1)+t + p*(2*r) := by
    rw [h₁]
    have hl := Nat.mul_le_mul_left r (show b+1 ≤ 2*p from hb)
    rw [show r*(2*p) = p*(2*r) by ring] at hl
    omega
  have hc : (↑(r*(d-1)+t:ℕ):ZMod p) = ↑(r*(d+b):ℕ) := by
    rw [h₁,Nat.cast_add,Nat.cast_add,he]
  rw [reduce_cast hd hc,Nat.cast_mul r (d+b),hW,← sub_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (hw _)) (Nat.cast_nonneg _)).trans
      (by rw [norm_sub_rev]; exact step_from_cast hp hv ha h₂ h₃ hc)

theorem row_shift (hp : 0 < p) (hn : 0 < N) (ha : 0 ≤ A)
    (hv : Slow N p A v) (hu : ∀ x, ‖v x‖ ≤ 2)
    (hd : q ∣ p) (hr : r.Coprime p) (ht : t ≤ r) (hx : X*r ≤ N)
    {w W : ZMod q → ℂ} (hw : ∀ x, ‖w x‖ ≤ 1) (hW : ∀ x, W (r*x) = w x) :
    ‖(∑ d ∈ Icc 1 X, v (r*(d-1)+t) * W (↑(r*(d-1)+t:ℕ))) -
      ∑ d ∈ Icc 1 X, v (r*d) * w d‖ ≤ 2*A + 8*p := by
  obtain ⟨b,hb,he⟩ := offset hp hr t
  let F (d : ℕ) := v (r*d) * w d
  have hf (d : ℕ) : ‖F d‖ ≤ 2 := by
    rw [show F d = v (r*d) * w d from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hu _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ d ∈ Icc 1 X, F (d+b)) _).trans
    (add_le_add ?_ ((shift_sum F hf b X).trans ?_))
  · rw [← sum_sub_distrib]
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum (s := Icc 1 X) (fun d hd' =>
      comparison_row hp ha hv hd ht hb he hw hW (mem_Icc.mp hd').1)).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_two]
    have hs : (X:ℝ)*r ≤ N := by exact_mod_cast hx
    nlinarith only [mul_le_mul_of_nonneg_right hs ha]
  have hs : (b:ℝ) < 2*p := by exact_mod_cast hb
  linarith

end Fixed

end Pythagorean.Cube.FH
