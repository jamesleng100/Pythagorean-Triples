import Pythagorean.FaceCubes

/-!
# Linear growth on a family of boxes
-/

noncomputable section

namespace Pythagorean.Faces

open Finset

variable {X I : Type} {S : ℕ → X → Prop} {a b : X → ℤ}

def Grows (S : ℕ → X → Prop) (f : X → ℤ) :=
  ∃ C : ℤ, ∀ N x, S N x → |f x| ≤ C*N

theorem Grows.diff (ha : Grows S a) (hb : Grows S b) : Grows S (fun x => a x - b x) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨d,hd⟩ := hb
  refine ⟨c+d,fun N x hx => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (hc N x hx) (hd N x hx))

theorem Grows.right_mul (ha : Grows S a) (k : ℤ) : Grows S (fun x => a x * k) := by
  obtain ⟨c,hc⟩ := ha
  refine ⟨c*|k|,fun N x hx => ?_⟩
  rw [abs_mul,mul_right_comm c]
  exact mul_le_mul_of_nonneg_right (hc N x hx) (abs_nonneg k)

theorem Grows.left_mul (ha : Grows S a) (k : ℤ) : Grows S (fun x => k * a x) := by
  simpa only [mul_comm k] using ha.right_mul k

theorem Grows.sum [Fintype I] {f : I → X → ℤ} (h : ∀ i, Grows S (f i)) :
    Grows S (fun x => ∑ i, f i x) := by
  unfold Grows at h
  choose c hc using h
  refine ⟨∑ i, c i,fun N x hx => ?_⟩
  rw [sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hc i N x hx)

theorem Grows.cube_bound [Fintype I] {f : X → Tuple I}
    (h : ∀ i, Grows S (fun x => f x i)) :
    ∃ C : ℕ, ∀ N x, S N x → f x ∈ cube I C N := by
  unfold Grows at h
  choose c hc using h
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  refine ⟨b.toNat,fun N x hx => mem_cube.mpr fun i => ?_⟩
  rw [Nat.cast_mul]
  exact (hc i N x hx).trans (mul_le_mul_of_nonneg_right
    ((hb (Set.mem_range_self i)).trans (Int.self_le_toNat _)) (by positivity))

end Pythagorean.Faces

