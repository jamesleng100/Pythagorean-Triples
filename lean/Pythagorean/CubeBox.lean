import Pythagorean.CubePlane
import Pythagorean.RotationBox

/-!
# Embedding a lattice box in a sufficiently large prime plane
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Finset
open scoped Classical

variable {M N : ℕ} [NeZero M]

def back (x : Plane M) : Lattice := (x.1.valMinAbs,x.2.valMinAbs)

omit [NeZero M] in
theorem reduce_back (x : Plane M) : reduce M (back x) = x := by
  simp only [back,reduce,ZMod.coe_valMinAbs,Prod.mk.eta]

theorem small_cast {z : ℤ} (hz : z.natAbs ≤ N) (hn : 2*N < M) :
    (z : ZMod M).valMinAbs = z :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by rw [Set.mem_Ioc]; omega⟩

theorem in_box (z : Lattice) : z ∈ Gaussian.box N ↔ z.1.natAbs ≤ N ∧ z.2.natAbs ≤ N := by
  simp only [Gaussian.box,mem_product,mem_Icc]
  omega

theorem back_reduce (hn : 2*N < M) {z : Lattice} (hz : z ∈ Gaussian.box N) :
    back (reduce M z) = z := by
  obtain ⟨h₁,h₂⟩ := (in_box _).mp hz
  exact Prod.ext (small_cast h₁ hn) (small_cast h₂ hn)

def size (a : Lattice) := a.1.natAbs + a.2.natAbs

theorem bound_dot (a : Lattice) {z : Lattice} (hz : z ∈ Gaussian.box N) :
    (dot a z).natAbs ≤ size a * N := by
  obtain ⟨h₁,h₂⟩ := (in_box _).mp hz
  rw [size,add_mul,dot]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)

theorem project_back (a : Lattice) (hM : 2*(size a * N) < M) {z : Lattice} (hz : z ∈ Gaussian.box N) :
    (project M a (reduce M z)).valMinAbs = dot a z := by
  rw [project_reduce]
  exact small_cast (bound_dot a hz) hM

theorem box_sum (hn : 2*N < M) (f : Plane M → ℂ)
    (hf : ∀ x, back x ∉ Gaussian.box N → f x = 0) :
    ∑ x, f x = ∑ z ∈ Gaussian.box N, f (reduce M z) := by
  have hi : Set.InjOn (reduce M) (↑(Gaussian.box N) : Set Lattice) := by
    intro z hz w hw he
    exact (back_reduce hn hz).symm.trans ((congrArg back he).trans (back_reduce hn hw))
  rw [← sum_image hi]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  exact hf x (fun h => hx (mem_image.mpr ⟨back x,h,reduce_back x⟩))

end Pythagorean.Cube

