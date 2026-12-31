import Pythagorean.CubeBox

/-!
# Normalizing an axis-parallel designated form

If it is parallel to the boundary of the box, use the signed
coordinate itself with a shorter interval. The corresponding side of
the box need no longer occur as a factor in the correlation.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian
open scoped Classical

def axial (w : Lattice) := w.1 = 0 ∨ w.2 = 0

structure Axis (a : Lattice) where
  w : Lattice
  d : ℕ
  pos : 0 < d
  fst : a.1 = (d:ℤ)*w.1
  snd : a.2 = (d:ℤ)*w.2
  unit : axial w → size w = 1

theorem signed_coord {a : ℤ} (h : a ≠ 0) :
    ∃ u : ℤ, u.natAbs = 1 ∧ a = (a.natAbs:ℤ)*u := by
  by_cases ha : 0 < a
  · exact ⟨1,rfl,by rw [mul_one]; omega⟩
  exact ⟨-1,rfl,by rw [mul_neg_one]; omega⟩

theorem factor_axis {a : Lattice} (ha : a ≠ 0) : Nonempty (Axis a) := by
  by_cases h₁ : a.1 = 0
  · have h₂ : a.2 ≠ 0 := fun ht => ha (Prod.ext h₁ ht)
    obtain ⟨u,hu,he⟩ := signed_coord h₂
    exact ⟨⟨(0,u),_,Int.natAbs_pos.mpr h₂,by simp [h₁],he,fun _ => by simp [size,hu]⟩⟩
  by_cases h₂ : a.2 = 0
  · obtain ⟨u,hu,he⟩ := signed_coord h₁
    exact ⟨⟨(u,0),_,Int.natAbs_pos.mpr h₁,he,by simp [h₂],fun _ => by simp [size,hu]⟩⟩
  exact ⟨⟨a,1,zero_lt_one,by simp,by simp,fun h => (h.elim h₁ h₂).elim⟩⟩

namespace Axis

variable {a z : Lattice} (u : Axis a) {N : ℕ}

def extent (N : ℕ) := if axial u.w then min N (2*N/u.d) else 2*N/u.d

theorem det_ne {b : Lattice} (h : det a b ≠ 0) : det u.w b ≠ 0 := by
  have he : det a b = u.d * det u.w b := by rw [det,u.fst,u.snd,det]; ring
  intro hn
  exact h (by rw [he,hn,mul_zero])

theorem linear (z : Lattice) : dot a z = u.d * dot u.w z := by
  rw [dot,u.fst,u.snd,dot]
  ring

theorem extent_bounds (N : ℕ) : N/u.d ≤ u.extent N ∧ u.extent N ≤ 2*N := by
  have h : N/u.d ≤ 2*N/u.d := Nat.div_le_div_right (by omega)
  have ht := Nat.div_le_self (2*N) u.d
  unfold extent
  split <;> constructor <;> first | exact h | exact ht | exact le_min (Nat.div_le_self _ _) h | omega

theorem restrict (hz : z ∈ Gaussian.box N) :
    (0 < dot a z ∧ dot a z ≤ 2*(N:ℤ)) ↔
      (0 < dot u.w z ∧ dot u.w z ≤ (u.extent N : ℤ)) := by
  have hp : (0:ℤ) < u.d := by exact_mod_cast u.pos
  rw [u.linear,mul_pos_iff_of_pos_left hp]
  refine and_congr_right fun h => ?_
  have hh : (u.d:ℤ) * dot u.w z ≤ 2*(N:ℤ) ↔ (dot u.w z).toNat ≤ 2*N/u.d := by
    rw [Nat.le_div_iff_mul_le u.pos,mul_comm (dot _ _).toNat]
    zify
    rw [Int.toNat_of_nonneg h.le]
  rw [hh,extent]
  split
  · rename_i he
    have hb := bound_dot u.w hz
    rw [u.unit he,one_mul] at hb
    omega
  omega

end Axis

end Pythagorean.Cube

