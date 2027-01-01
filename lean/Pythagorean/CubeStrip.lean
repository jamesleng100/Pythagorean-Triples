import Pythagorean.CubeSlices
import Pythagorean.CubePrime

/-!
# Interval tests on the value of an integral form

Translate and reverse the whole range of a form on the box. The
structured part can be nonzero outside the original positive interval.
Both coordinates of the normal are assumed nonzero here, so the two
sides of the box enforce the full support restriction.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Finset Sieve
open scoped Classical

variable {I : Type} {M N Q b : ℕ} {s : Finset I} {a : Lattice} {v : I → Lattice}
    {R α : ℝ} {K : ZMod M → ℂ}

def diameter (a : Lattice) (N : ℕ) := 2*(size a*N)+1

def offset (a : Lattice) (N : ℕ) (t : ℤ) :=
  ((size a:ℤ)*N+1-t).toNat

def strip (a : Lattice) (N : ℕ) (r : Cells Q b) (t : ℤ) :=
  offset a N t ∈ chunk (diameter a N) Q b r

theorem offset_mem {z : Lattice} (hz : z ∈ Gaussian.box N) (a : Lattice) :
    offset a N (dot a z) ∈ Icc 1 (diameter a N) ∧
    (offset a N (dot a z):ℤ) = (size a:ℤ)*N+1-dot a z := by
  have h := bound_dot a hz
  rw [mem_Icc,offset,diameter]
  rw [← Nat.cast_mul]
  omega

theorem box_scale (N : ℕ) : ((Gaussian.box N).card:ℝ) ≤ 4 * scale N := by
  rw [box_card,scale]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem strip_estimate (h : Kernel Q R K) (hQ : 0 < Q) (hr : 0 ≤ R)
    (hb : 0 < b) (hD : diameter a N < M) (hn : 2*N < M)
    (χ : D →* Circle) {g : Lattice → ℂ} (hg : ∀ z ∈ Gaussian.box N, ‖g z‖ ≤ 1)
    (hs : ∀ r : Cells Q b,
      ‖∑ z ∈ (Gaussian.box N).filter (fun z => strip a N r (dot a z)), g z‖ ≤ α * scale N) :
    ‖∑ z ∈ Gaussian.box N, smooth (2*N) K (phaseAt χ) (project M a (reduce M z)) * g z‖ ≤
      (Fintype.card (Cells Q b) * R * α + 4*(R/b)) * scale N := by
  let x := ((size a:ℤ)*N+1:ℤ)
  let v := fun z => offset a N (dot a z)
  have heq (r : Cells Q b) : slice (Gaussian.box N) v (diameter a N) r =
      (Gaussian.box N).filter (fun z => strip a N r (dot a z)) := by
    ext z
    constructor <;> intro hz <;> exact mem_filter.mpr (mem_filter.mp hz)
  have ht := h.smooth_slice (v := v) (α := α * scale N) hQ hr hb hD
    (fun z hz => (offset_mem hz a).1) hg (fun r => by rw [heq]; exact hs r)
    (x:ZMod M) hn (phaseAt χ) (fun n => (Circle.norm_coe _).le)
  unfold v at ht
  have he (z : Lattice) (hz : z ∈ Gaussian.box N) :
      project M a (reduce M z) = (x:ZMod M) - offset a N (dot a z) := by
    rw [project_reduce,← Int.cast_natCast,(offset_mem hz a).2,Int.cast_sub]
    exact (sub_sub_cancel _ _).symm
  refine le_trans ?_ (ht.trans ?_)
  · exact le_of_eq (congrArg norm (sum_congr rfl fun z hz => by rw [he z hz]))
  have hw := mul_le_mul_of_nonneg_right (box_scale N) (by positivity : 0 ≤ R/(b:ℝ))
  linarith only [hw]

def direct {a : Lattice} (ha : ¬ axial a) : Axis a :=
  ⟨a,1,one_pos,by simp,by simp,fun h => (ha h).elim⟩

theorem strip_transfer [Fact M.Prime] (ha : ¬ axial a)
    (h : budget a s v * (N+1) < M) (f : I → ℤ → ℂ) (φ : ZMod M → ℂ) :
    (∑ x : Plane M, φ (project M a x) * (((direct ha).fence (M := M) N * liftForms M s v f) x)) =
    ∑ z ∈ Gaussian.box N, φ (project M a (reduce M z)) * ∏ j ∈ s, f j (dot (v j) z) := by
  obtain ⟨_,_,hn⟩ := budget_bounds h
  let G := fun x : Plane M => φ (project M a x) * (((direct ha).fence (M := M) N * liftForms M s v f) x)
  have hs (x : Plane M) (hx : back x ∉ Gaussian.box N) : G x = 0 := by
    by_contra hh
    change φ (project M a x) * ((direct ha).fence N x * liftForms M s v f x) ≠ 0 at hh
    have hg : (direct ha).fence N x * liftForms M s v f x ≠ 0 := right_ne_zero_of_mul hh
    have he : (direct ha).fence N x ≠ 0 := left_ne_zero_of_mul hg
    unfold Axis.fence at he
    exact hx ((in_box _).mpr
      ⟨(side_nonzero (left_ne_zero_of_mul he)).resolve_left (fun h => ha (Or.inr h)),
       (side_nonzero (right_ne_zero_of_mul he)).resolve_left (fun h => ha (Or.inl h))⟩)
  change ∑ x, G x = _
  rw [box_sum (by omega : 2*N < M) G hs]
  refine sum_congr rfl fun z hz => ?_
  dsimp only [G,Pi.mul_apply]
  rw [(direct ha).fence_on (by omega : 2*N < M) hz,lift_values h f hz,one_mul]

end Pythagorean.Cube

