import Pythagorean.SignalUnits
import Pythagorean.FiniteCircle
import Pythagorean.ComplexMean

/-!
# Fourier expansion of an arbitrary residue class

Average over the units acting on a given residue. This works on
every orbit, including the orbit of zero, without division by the residue.
-/

noncomputable section

namespace Pythagorean.Signal

open Finset Spectrum Sieve
open scoped Classical

variable {Q : ℕ} [NeZero Q]

def unitWave (ξ : (ZMod Q)ˣ →* Circle) (a n : ℕ) :=
  cmean (fun u : (ZMod Q)ˣ => if (n : ZMod Q) = (u:ZMod Q) * a then (ξ u:ℂ) else 0)

theorem unitWave_bound (ξ : (ZMod Q)ˣ →* Circle) (a n : ℕ) : ‖unitWave ξ a n‖ ≤ 1 := by
  apply mean_bound
  intro u
  split <;> simp [Circle.norm_coe]

theorem unitWave_mul (ξ : (ZMod Q)ˣ →* Circle) (a n p : ℕ)
    (y : (ZMod Q)ˣ) (hy : (y:ZMod Q) = p) :
    unitWave ξ a (p*n) = (ξ y:ℂ) * unitWave ξ a n := by
  let f (u : (ZMod Q)ˣ) :=
    if ((p*n:ℕ):ZMod Q) = (u:ZMod Q) * a then (ξ u:ℂ) else 0
  change cmean f = (ξ y:ℂ) * unitWave ξ a n
  unfold unitWave
  rw [cmean,cmean,← Equiv.sum_comp (Equiv.mulLeft y) f,← mul_div_assoc,mul_sum]
  refine congrArg (· / (Fintype.card ((ZMod Q)ˣ):ℂ)) (sum_congr rfl fun u _ => ?_)
  simp only [f,show (Equiv.mulLeft y) u = y*u from rfl,Units.val_mul,Nat.cast_mul,← hy,mul_assoc,
    Units.mul_right_inj,map_mul,Circle.coe_mul]
  split <;> simp

theorem unitWave_sum [Fintype ((ZMod Q)ˣ →* Circle)] {a : ℕ} (ha : a < Q) (n : ℕ) :
    (∑ ξ : (ZMod Q)ˣ →* Circle, unitWave ξ a n) = if n%Q = a then 1 else 0 := by
  have hc : (Fintype.card ((ZMod Q)ˣ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [unitWave,cmean,← sum_div]
  rw [sum_comm,sum_eq_single_of_mem 1 (mem_univ 1)]
  · have he : (n:ZMod Q) = (a:ZMod Q) ↔ n % Q = a := by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ha]
    by_cases hn : n%Q = a <;> simp [he,hn,dual_card,hc]
  intro u _ hu
  by_cases h : (n:ZMod Q) = (u:ZMod Q) * a
  · simp only [if_pos h]
    exact dual_sum hu
  simp [h]

end Pythagorean.Signal

