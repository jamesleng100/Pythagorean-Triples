import Pythagorean.DefectUniform
import Pythagorean.MovingOffsets

/-!
# Splitting a real map of finite defect into an additive part and bounded coordinates
-/

noncomputable section

namespace Pythagorean.Deviations

open Gaussian Infinitesimal Finset
open scoped Classical

variable {I : Type} {U : D → ℝ} {d v : I → ℝ} {r : D → D → I}

theorem selected_law (hr : ∀ x y, U (x*y) - U x - U y = d (r x y))
    (hv : relations d ⊆ relations v) : Law (fun x y => v (r x y)) := by
  constructor
  · intro x y
    have ht : (r x y,r x y,r y x,r x y) ∈ relations d := by
      change d (r x y) + d (r x y) = d (r y x) + d (r x y)
      rw [← hr,← hr y x,mul_comm y x]
      ring
    exact add_right_cancel (show v (r x y) + v (r x y) = v (r y x) + v (r x y) from hv ht)
  intro x y z
  have ht : (r x y,r (x*y) z,r x (y*z),r y z) ∈ relations d := by
    change d (r x y) + d (r (x*y) z) = d (r x (y*z)) + d (r y z)
    simp only [← hr,mul_assoc]
    ring
  exact hv ht

def Integral (g : D → ℝ) := ∀ x y, ∃ m : ℤ, g (x*y) - g x - g y = m

structure Split (U : D → ℝ) (k : ℕ) (C : ℝ) where
  h : D → ℝ
  w : Fin k → D → ℝ
  a : Fin k → ℝ
  hom : ∀ x y, h (x*y) = h x + h y
  integral : ∀ j, Integral (w j)
  small : ∀ j x, |w j x| ≤ C
  total : ∀ x, U x = h x + ∑ j, a j * w j x

theorem decomposition (l : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ U, bounded U l → Nonempty (Split U k C) := by
  obtain ⟨k,C,hC,hu⟩ := uniform_vectors (Fin l)
  refine ⟨k,C,hC,fun U h => ?_⟩
  obtain ⟨d,hd⟩ := enumerate_errors h
  unfold errorList at hd
  choose r hr using hd
  obtain ⟨v,a,hv,hb,he⟩ := hu d
  choose w hw ht using fun j =>
    bounded_primitive (selected_law hr (hv j).1) hC (fun _ _ => hb j _)
  let H := fun x => U x - ∑ j, a j * w j x
  refine ⟨⟨H,w,a,?_,?_,hw,fun x => (sub_add_cancel _ _).symm⟩⟩
  · intro x y
    have hx : (∑ j, a j * w j (x*y)) - (∑ j, a j * w j x) - (∑ j, a j * w j y) =
        U (x*y) - U x - U y := by
      rw [hr,← he,← sum_sub_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [← mul_sub,← mul_sub,ht]
    unfold H
    linarith only [hx]
  intro j x y
  rw [ht]
  exact (hv j).2 _

end Pythagorean.Deviations

