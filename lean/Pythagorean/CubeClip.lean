import Pythagorean.CubeAxis
import Pythagorean.CubeStructure

/-!
# Relating the cyclic test to the original integral test
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian
open scoped Classical

def clip (N : ℕ) (χ : D →* Circle) (t : ℤ) : ℂ :=
  if 0 < t ∧ t ≤ (N:ℤ) then (χ (positive t) : ℂ) else 0

variable {M N : ℕ} [NeZero M] {a z : Lattice}

theorem pad_clip (hn : 2*N < M) (χ : D →* Circle) (x : ZMod M) :
    pad N M χ x = clip N χ x.valMinAbs := by
  have he : x.val ∈ Finset.Icc 1 N ↔ 0 < x.valMinAbs ∧ x.valMinAbs ≤ (N:ℤ) := by
    rw [Finset.mem_Icc]
    constructor
    · intro h
      have hh := ZMod.valMinAbs_natCast_of_le_half (n := M)
        (by omega : x.val ≤ M/2)
      rw [ZMod.natCast_zmod_val] at hh
      omega
    intro h
    have hx : (x.valMinAbs.toNat:ZMod M) = x := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1.le,ZMod.coe_valMinAbs]
    have hv := congrArg ZMod.val hx
    rw [ZMod.val_natCast_of_lt (by omega : x.valMinAbs.toNat < M)] at hv
    omega
  simp only [pad,clip,← he]
  split
  · rename_i h
    have hh := ZMod.valMinAbs_natCast_of_le_half (n := M)
      (le_trans (Finset.mem_Icc.mp h).2 (by omega : N ≤ M/2))
    rw [ZMod.natCast_zmod_val] at hh
    rw [hh,positive,Int.toNat_natCast]
    rfl
  rfl

theorem clip_bound (N : ℕ) (χ : D →* Circle) (t : ℤ) : ‖clip N χ t‖ ≤ 1 := by
  unfold clip
  split <;> simp [Circle.norm_coe]

theorem Axis.clip_eq (u : Axis a) (χ : D →* Circle) (hz : z ∈ Gaussian.box N) :
    clip (2*N) χ (dot a z) =
      (χ (posNat u.d) : ℂ) * clip (u.extent N) χ (dot u.w z) := by
  simp only [clip,Nat.cast_mul,Nat.cast_ofNat,u.restrict hz]
  split
  · rename_i h
    have ht : positive (dot a z) = posNat u.d * positive (dot u.w z) := by
      rw [u.linear,positive,positive,Int.toNat_mul (by omega : (0:ℤ) ≤ u.d) h.1.le,
        Int.toNat_natCast,posNat_mul u.pos (by omega)]
    rw [ht,map_mul,Circle.coe_mul]
  rw [mul_zero]

end Pythagorean.Cube

