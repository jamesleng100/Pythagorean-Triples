import Pythagorean.FaceEquation
import Pythagorean.FieldLines

/-!
# From the face obstruction to the scalar equation in characteristic p
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Filter Finset PrimeScale

variable {K : Type} [Field K] (η : D →* Kˣ) (L : Eight → Lattice)
  (c : Four → Kˣ) (v : Four → K) {P : Ultrafilter (Sample Axes)}

theorem first_term (h : lifted L (solutions η L c v) ∈ P) :
    read P (term η L c v origin) ∈ fieldOfFaces P K := by
  let F := fieldOfFaces P K
  have hs := read_equation η L c v h
  rw [← add_sum_erase _ _ (mem_univ origin)] at hs
  rw [eq_neg_of_add_eq_zero_left hs]
  apply F.neg_mem
  refine F.sum_mem fun i hi => ?_
  have hh (b : Bool) : (i,b) ≠ headIndex :=
    fun he => (mem_erase.mp hi).1 (congrArg Prod.fst he)
  rw [term,map_mul,map_mul]
  exact F.mul_mem (F.mul_mem (constant_mem P _) (read_face η L P (hh _)))
    (read_face η L P (hh _))

theorem recover_sum (hl : Separate L) (hv : ∀ i, v i ≠ 0)
    (h : lifted L (solutions η L c v) ∈ P) :
    read P (sumValue η) ∈ fieldOfFaces P K := by
  let F := fieldOfFaces P K
  have hh {x y : Fiber P K} (hx : x ∈ F) (hn : x ≠ 0) (he : x*y ∈ F) : y ∈ F := by
    simpa only [mul_div_cancel_left₀ _ hn] using F.div_mem he hx
  have ht := first_term η L c v h
  rw [term,map_mul,map_mul] at ht
  have h₁ := read_ne η L c v hl h (origin,true)
  have h₂ := read_face η L P (j := (origin,true)) (by decide)
  have hu := F.div_mem ht h₂
  rw [mul_div_cancel_right₀ _ h₁] at hu
  have hc : read P (fun _ => (c origin:K) * v origin) ≠ 0 :=
    read_ne_zero (Eventually.of_forall fun _ => mul_ne_zero (c origin).ne_zero (hv _))
  have hw : read P (observed η L headIndex) ∈ F := hh (constant_mem P _) hc hu
  rw [first_product,map_mul] at hw
  exact hh (constant_mem P _) (read_ne_zero (Eventually.of_forall fun _ =>
    atInteger_nonzero η (common_ne L hl))) hw

theorem field_lines {p : ℕ} [Fact p.Prime] (h : FieldInput p) : FieldLines p := by
  intro K _ _ _ η L hl c v hv hf
  apply thin_projection L (solutions η L c v) hl
  intro C
  by_contra he
  obtain ⟨P,hp,hu⟩ := generic_sample he
  exact h K η (diffuse_of_not_finite hf) C P hp (recover_sum η L c v hl hv hu)

end Pythagorean.Faces

