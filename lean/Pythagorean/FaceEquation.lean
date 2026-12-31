import Pythagorean.FaceLabels

/-!
# The four products give a relation in the field of germs
-/

noncomputable section

namespace Pythagorean.Faces

open Gaussian Filter Finset

variable {K : Type} [Field K] (η : D →* Kˣ) (L : Eight → Lattice)
  (c : Four → Kˣ) (v : Four → K)

def solutions (N : ℕ) (z : Lattice) := Inside L N z ∧ equation η L c v z

def term (i : Four) : Sample Axes → K :=
  (fun _ => (c i:K) * v i) * observed η L (i,false) * observed η L (i,true)

theorem term_sum {u : Sample Axes} (hu : u ∈ lifted L (solutions η L c v)) :
    (∑ i, term η L c v i) u = 0 := by
  obtain ⟨z,⟨hz,he⟩,hh⟩ := hu
  unfold equation at he
  rw [Finset.sum_apply]
  refine Eq.trans (b := atInteger η (index L)^2 *
      ∑ i, ((c i * label η L i z:Kˣ):K) • v i) ?_ (by rw [he,mul_zero])
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht (j : Eight) := projected_value η L hh j (hz j).1
  simp only [term,Pi.mul_apply,ht,label,Units.val_mul,smul_eq_mul]
  ring

variable {P : Ultrafilter (Sample Axes)}

theorem read_equation (h : lifted L (solutions η L c v) ∈ P) :
    ∑ i, read P (term η L c v i) = 0 := by
  rw [← map_sum,← map_zero (read P : (Sample Axes → K) →+* Fiber P K)]
  apply read_eq.mpr
  filter_upwards [show ∀ᶠ u in (P : Filter (Sample Axes)), u ∈ lifted L (solutions η L c v)
    from h] with u hu
  exact term_sum η L c v hu

theorem read_ne (hl : Separate L) (h : lifted L (solutions η L c v) ∈ P) (j : Eight) :
    read P (observed η L j) ≠ 0 := by
  apply read_ne_zero
  filter_upwards [show ∀ᶠ u in (P : Filter (Sample Axes)), u ∈ lifted L (solutions η L c v)
    from h] with u hu
  obtain ⟨z,⟨hz,_⟩,hh⟩ := hu
  rw [projected_value η L hh _ (hz j).1]
  exact mul_ne_zero (atInteger_nonzero η (basis_det L hl)) (Units.ne_zero _)

end Pythagorean.Faces

