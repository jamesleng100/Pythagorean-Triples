import Pythagorean.CubePlane

/-!
# Testing a fixed plane residue by two transverse directions

For an axial designated form use a shear of the coordinate basis.
Each of the three choices is invertible over every residue ring.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian
open scoped Classical

structure Frame (a : Lattice) where
  b : Bool → Lattice
  transverse : ∀ i, det a (b i) ≠ 0
  separate : ∀ (Q : ℕ) (x y : Plane Q),
    (∀ i, project Q (b i) x = project Q (b i) y) → x = y

theorem frame_exists {a : Lattice} (ha : a ≠ 0) : Nonempty (Frame a) := by
  by_cases hx : a.1 = 0
  · have hy : a.2 ≠ 0 := fun h => ha (Prod.ext hx h)
    refine ⟨⟨(fun i => if i then (1,1) else (1,0)),?_,?_⟩⟩
    · intro i
      cases i <;> simp [det,hx,hy]
    intro Q x y h
    have h₁ : x.1 = y.1 := by simpa [project] using h false
    have h₂ : x.1+x.2 = y.1+y.2 := by simpa [project] using h true
    rw [h₁] at h₂
    exact Prod.ext h₁ (add_left_cancel h₂)
  by_cases hy : a.2 = 0
  · refine ⟨⟨(fun i => if i then (1,1) else (0,1)),?_,?_⟩⟩
    · intro i
      cases i <;> simp [det,hx,hy]
    intro Q x y h
    have h₁ : x.2 = y.2 := by simpa [project] using h false
    have h₂ : x.1+x.2 = y.1+y.2 := by simpa [project] using h true
    rw [h₁] at h₂
    exact Prod.ext (add_right_cancel h₂) h₁
  refine ⟨⟨(fun i => if i then (1,0) else (0,1)),?_,?_⟩⟩
  · intro i
    cases i <;> simp [det,hx,hy]
  intro Q x y h
  exact Prod.ext (by simpa [project] using h true) (by simpa [project] using h false)

namespace Frame

variable {a : Lattice} {Q : ℕ} (F : Frame a) (r : Plane Q)

def hit (i : Bool) (t : ℤ) : ℂ :=
  if (t:ZMod Q) = project Q (F.b i) r then 1 else 0

theorem hit_bound (i : Bool) (t : ℤ) : ‖F.hit r i t‖ ≤ 1 := by
  unfold hit
  split <;> simp

theorem mask (z : Lattice) :
    (∏ i, F.hit r i (dot (F.b i) z)) = if reduce Q z = r then 1 else 0 := by
  split
  · rename_i he
    apply Finset.prod_eq_one
    intro i _
    rw [hit,← project_reduce,he,if_pos rfl]
  rename_i he
  obtain ⟨i,hi⟩ := not_forall.mp (mt (F.separate Q _ _) he)
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hit,← project_reduce,if_neg hi] : F.hit r i (dot (F.b i) z) = 0)

end Frame

end Pythagorean.Cube

