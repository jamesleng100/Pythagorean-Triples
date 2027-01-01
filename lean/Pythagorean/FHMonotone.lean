import Pythagorean.FHParameters

/-!
# Nested smoothing kernels have ordered Fourier multipliers
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer

namespace Plan
variable {P P' : Plan} {M : ℕ} [Fact M.Prime]

theorem Refines.band (h : P.Refines P') {k : ℕ} (hk : P'.Q = P.Q*k) :
    k*P.W ≤ P'.W := by
  rw [W,W,hk,← mul_assoc,mul_comm k]
  exact Nat.mul_le_mul_left _ h.2

omit [Fact M.Prime] in
theorem Refines.fits (h : P.Refines P') (hm : P'.Fits M) : P.Fits M := by
  have ht : P.Q ≤ P'.Q := Nat.le_of_dvd P'.period h.1
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ht h.2)).trans hm

def gain (P : Plan) (a : ZMod M) : ℝ :=
  ((P.W - Fejer.length ((P.Q:ZMod M)*a):ℕ):ℝ)/P.W

theorem gain_nn (P : Plan) (a : ZMod M) : 0 ≤ P.gain a := by unfold gain; positivity

theorem multiplier_eq (h : P.Fits M) (a : ZMod M) :
    Fejer.fourier (P.K M) a = (P.gain a:ℂ) := by
  rw [K,multiplier (P.nz h) h,gain,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast]

theorem Refines.monotone (h : P.Refines P') (a : ZMod M) : P.gain a ≤ P'.gain a := by
  obtain ⟨k,hk⟩ := h.1
  let b := Fejer.length ((P.Q:ZMod M)*a)
  let c := Fejer.length ((P'.Q:ZMod M)*a)
  have hc : c ≤ k*b := by
    unfold c b
    rw [hk,Nat.cast_mul,mul_comm (P.Q:ZMod M),mul_assoc]
    exact length_mul _ _
  have hw := h.band hk
  by_cases hb : P.W ≤ b
  · change ((P.W-b:ℕ):ℝ)/P.W ≤ _
    rw [Nat.sub_eq_zero_of_le hb,Nat.cast_zero,zero_div]
    exact gain_nn _ _
  have hb' := (not_le.mp hb).le
  have hc' : c ≤ P'.W := hc.trans ((Nat.mul_le_mul_left k hb').trans hw)
  have he : c * P.W ≤ b * P'.W := by
    calc
      _ ≤ k*b*P.W := Nat.mul_le_mul_right _ hc
      _ = b*(k*P.W) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hw
  change ((P.W-b:ℕ):ℝ)/P.W ≤ ((P'.W-c:ℕ):ℝ)/P'.W
  have ht : (c:ℝ) * P.W ≤ (b:ℝ) * P'.W := by exact_mod_cast he
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr P.pos) (Nat.cast_pos.mpr P'.pos),
    Nat.cast_sub hb',Nat.cast_sub hc']
  linarith

end Plan

end Pythagorean.Cube.FH

