import Pythagorean.DriftPivot
import Pythagorean.DriftMass

/-!
# The exact identity for replacing a clipped character in a rectangle
-/

noncomputable section

namespace Pythagorean.Drift.Rect

open Gaussian Principal Cube Finset
open scoped Classical

variable {L : Eight → Lattice} {N P Q : ℕ} {i : Eight}

def tests (R : Rect) (r : Plane P) (b : Bool) (x : ℤ) :=
  if b then (R.lo.2 ≤ x ∧ x ≤ R.hi.2) ∧ (x:ZMod P) = r.2
  else (R.lo.1 ≤ x ∧ x ≤ R.hi.1) ∧ (x:ZMod P) = r.1

theorem tests_chain (R : Rect) (r : Plane P) : Chain P (R.tests r false) :=
  (Chain.interval P _ _).and (Chain.modulus _)

theorem tests_value (R : Rect) (r : Plane P) (z : Lattice) :
    (∏ b, indicator (R.tests r b) (dot (axes b) z)) =
    if R.contains z ∧ reduce P z = r then 1 else 0 := by
  simp only [Fintype.prod_bool,axes,dot,Bool.false_eq_true,if_false,if_true,zero_mul,one_mul,
    zero_add,add_zero,indicator,tests,contains,mem_Icc,reduce,Prod.ext_iff]
  split_ifs <;> simp_all <;> tauto

def periodic (R : Rect) (L : Eight → Lattice) (N : ℕ) (r : Plane P)
    (i : Eight) (c : ZMod Q → ℂ) (χ : Eight → Phase) :=
  ∑ z ∈ R.part L N r, c (dot (L i) z) * phaseProduct L χ z

theorem clip_product (L : Eight → Lattice) (N : ℕ) (χ : Eight → Phase) (z : Lattice) :
    (∏ j, clip (2*N) (χ j) (dot (L j) z)) =
      if Inside L N z then phaseProduct L χ z else 0 := by
  split
  · rename_i hz
    exact prod_congr rfl fun j _ => by
      simp only [clip,Nat.cast_mul,Nat.cast_ofNat,if_pos (hz j),inputs]
  rename_i hz
  obtain ⟨j,hj⟩ := not_forall.mp hz
  exact prod_eq_zero (mem_univ j) (by simp only [clip,Nat.cast_mul,Nat.cast_ofNat,if_neg hj] :
    clip (2*N) (χ j) (dot (L j) z) = 0)

theorem error_product (L : Eight → Lattice) (N : ℕ) {χ ψ : Eight → Phase}
    (he : ∀ j, j ≠ i → χ j = ψ j) (ho : ψ i = 1) (c : ZMod Q → ℂ) (z : Lattice) :
    (∏ j, pinned i N (error N (χ i) c) χ j (dot (L j) z)) =
    ((if Inside L N z then phaseProduct L χ z else 0) -
      c (dot (L i) z) * (if Inside L N z then phaseProduct L ψ z else 0)) / 2 := by
  let f := fun j => clip (2*N) (χ j) (dot (L j) z)
  let g := fun j => clip (2*N) (ψ j) (dot (L j) z)
  let u := fun j => pinned i N (error N (χ i) c) χ j (dot (L j) z)
  have hu : (∏ j ∈ univ.erase i, u j) = ∏ j ∈ univ.erase i, f j := by
    refine prod_congr rfl fun j hj => ?_
    simp only [u,pinned,if_neg (mem_erase.mp hj).1,f]
  have hg : (∏ j ∈ univ.erase i, g j) = ∏ j ∈ univ.erase i, f j := by
    refine prod_congr rfl fun j hj => ?_
    simp only [g,f,he j (mem_erase.mp hj).1]
  rw [← clip_product,← clip_product]
  change (∏ j, u j) = ((∏ j, f j) - _ * ∏ j, g j)/2
  rw [← mul_prod_erase _ u (mem_univ i),← mul_prod_erase _ f (mem_univ i),
    ← mul_prod_erase _ g (mem_univ i),hu,hg]
  simp only [u,pinned,if_true,error,g,ho,f]
  ring

theorem window_error (R : Rect) (L : Eight → Lattice) (N : ℕ) (r : Plane P)
    {χ ψ : Eight → Phase} (he : ∀ j, j ≠ i → χ j = ψ j) (ho : ψ i = 1)
    (c : ZMod Q → ℂ) :
    window L N (pinned i N (error N (χ i) c) χ) (fun b => indicator (R.tests r b)) =
      (R.trial L N r χ - R.periodic L N r i c ψ) / 2 := by
  rw [window,trial,periodic,part,cut,sample,← sum_sub_distrib,sum_div,sum_filter,
    sum_filter,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [tests_value,error_product L N he ho]
  by_cases hi : Inside L N z <;> by_cases hz : R.contains z <;>
    by_cases hr : reduce P z = r <;> simp [hi,hz,hr]

end Pythagorean.Drift.Rect

