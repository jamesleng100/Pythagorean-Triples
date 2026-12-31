import Pythagorean.FaceField
import Pythagorean.FaceCounting

/-!
# Multiplicative labels on the projected forms
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Filter

variable {K : Type} [Field K] (η : D →* Kˣ) (L : Eight → Lattice)

theorem atInteger_mul (a b : ℤ) :
    atInteger η (a*b) = atInteger η a * atInteger η b := by
  by_cases ha : a = 0
  · simp [ha,atInteger]
  by_cases hb : b = 0
  · simp [hb,atInteger]
  rw [atInteger,if_neg (mul_ne_zero ha hb),Int.natAbs_mul,
    posNat_mul (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb),map_mul,Units.val_mul]
  simp only [atInteger,if_neg ha,if_neg hb]

theorem atInteger_nonzero {a : ℤ} (h : a ≠ 0) : atInteger η a ≠ 0 := by
  rw [atInteger,if_neg h]
  exact Units.ne_zero _

theorem atInteger_pos {a : ℤ} (h : 0 < a) : atInteger η a = (η (positive a):K) := by
  have he : a.natAbs = a.toNat := by omega
  rw [atInteger,if_neg h.ne',he,positive]

def observed (j : Eight) (u : Sample Axes) := atInteger η (dot (L j) (project L u.2))

theorem read_face (P : Ultrafilter (Sample Axes)) {j : Eight} (hj : j ≠ headIndex) :
    read P (observed η L j) ∈ fieldOfFaces P K := by
  obtain ⟨i,hi⟩ := others.surjective ⟨j,hj⟩
  have he : other i = j := congrArg Subtype.val hi
  rw [← he]
  apply face_mem P (j := i)
  intro n x y h
  exact congrArg (atInteger η) (face_projection L h)

theorem first_product :
    observed η L headIndex = (fun _ => atInteger η (common L)) * sumValue η := by
  funext u
  rw [observed,sum_projection,atInteger_mul]
  rfl

theorem projected_value {u : Sample Axes} {z : Lattice}
    (h : project L u.2 = (index L * z.1,index L * z.2))
    (j : Eight) (hj : 0 < dot (L j) z) :
    observed η L j u = atInteger η (index L) * (η (positive (dot (L j) z)) : K) := by
  have he : dot (L j) (project L u.2) = index L * dot (L j) z := by
    rw [h]
    simp only [dot]
    ring
  rw [observed,he,atInteger_mul,atInteger_pos η hj]

end Pythagorean.Faces

