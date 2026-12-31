import Pythagorean.CubeClip

/-!
# Boundary factors for the box

When a boundary is parallel to the designated line, the padded
one-dimensional test already enforces the corresponding restriction.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian
open scoped Classical

variable {M N : ℕ} [NeZero M] {a : Lattice}

def side (b : ℤ) (N : ℕ) (x : ZMod M) : ℂ :=
  if b = 0 ∨ x.valMinAbs.natAbs ≤ N then 1 else 0

theorem side_bound (b : ℤ) (N : ℕ) (x : ZMod M) : ‖side b N x‖ ≤ 1 := by
  unfold side
  split <;> simp

theorem side_nonzero {b : ℤ} {x : ZMod M} (h : side b N x ≠ 0) :
    b = 0 ∨ x.valMinAbs.natAbs ≤ N := by
  by_contra he
  exact h (if_neg he)

theorem signed_abs {u : ℤ} (hu : u.natAbs = 1) (x : ZMod M) :
    ((u:ZMod M)*x).valMinAbs.natAbs = x.valMinAbs.natAbs := by
  rcases (by omega : u = 1 ∨ u = -1) with rfl|rfl
  · simp
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,ZMod.natAbs_valMinAbs_neg]

namespace Axis

variable (u : Axis a)

def fence (N : ℕ) (x : Plane M) :=
  side u.w.2 N x.1 * side u.w.1 N x.2

theorem fence_on (hn : 2*N < M) {z : Lattice} (hz : z ∈ Gaussian.box N) :
    u.fence N (reduce M z) = 1 := by
  obtain ⟨h₁,h₂⟩ := (in_box _).mp hz
  simp [fence,reduce,side,small_cast h₁ hn,small_cast h₂ hn,h₁,h₂]

theorem fence_support (hM : 4*N < M) (χ : D →* Circle) (x : Plane M)
    (hf : u.fence N x ≠ 0) (hp : pad (u.extent N) M χ (project M u.w x) ≠ 0) :
    back x ∈ Gaussian.box N := by
  have hn : 2*u.extent N < M := by have := (u.extent_bounds N).2; omega
  have ht : (project M u.w x).valMinAbs.natAbs ≤ u.extent N := by
    rw [pad_clip hn,clip] at hp
    split at hp <;> first | contradiction | omega
  have hb (ha : axial u.w) : (project M u.w x).valMinAbs.natAbs ≤ N :=
    ht.trans (by rw [extent,if_pos ha]; exact min_le_left _ _)
  unfold fence at hf
  rw [in_box,back]
  constructor
  · rcases side_nonzero (left_ne_zero_of_mul hf) with h|h
    · have he := hb (Or.inr h)
      have hu := u.unit (Or.inr h)
      simp only [size,h,Int.natAbs_zero,add_zero] at hu
      simpa [project,h,signed_abs hu] using he
    exact h
  rcases side_nonzero (right_ne_zero_of_mul hf) with h|h
  · have he := hb (Or.inl h)
    have hu := u.unit (Or.inl h)
    simp only [size,h,Int.natAbs_zero,zero_add] at hu
    simpa [project,h,signed_abs hu] using he
  exact h

end Axis

end Pythagorean.Cube

