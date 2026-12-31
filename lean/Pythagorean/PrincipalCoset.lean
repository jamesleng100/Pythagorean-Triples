import Pythagorean.PrincipalInputs

/-!
# Viewing a coset test as equality in an abelian quotient
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian
open scoped Classical

variable {G I : Type} [CommGroup G] {C : Set G} {u : G}

def differences (h : Cosetal C) (hu : u ∈ C) : Subgroup G where
  carrier := {a | a*u ∈ C}
  one_mem' := by simpa using hu
  mul_mem' := by
    intro a b ha hb
    change a*b*u ∈ C
    rw [show a*b*u = (a*u) / u * (b*u) by rw [mul_div_cancel_right,mul_assoc]]
    exact h _ ha _ hu _ hb
  inv_mem' := by
    intro a ha
    change a⁻¹ * u ∈ C
    rw [show a⁻¹*u = u / (a*u) * u by rw [div_eq_mul_inv,mul_inv_rev,mul_inv_cancel_left]]
    exact h _ hu _ ha _ hu

theorem quotient_test (h : Cosetal C) (hu : u ∈ C) (x : G) :
    QuotientGroup.mk' (differences h hu) x = QuotientGroup.mk' (differences h hu) u ↔ x ∈ C := by
  rw [← div_eq_one,← map_div]
  have he : QuotientGroup.mk' (differences h hu) (x/u) = 1 ↔ x/u ∈ differences h hu :=
    QuotientGroup.eq_one_iff _
  rw [he]
  change x / u * u ∈ C ↔ x ∈ C
  rw [div_mul_cancel]

def singleSlot (i : I) : G →* (I → G) where
  toFun x j := if j = i then x else 1
  map_one' := by ext j; simp
  map_mul' x y := by ext j; by_cases h : j = i <;> simp [h]

theorem slot_unique {C : Set (Eight → D)} {u : Eight → D}
    (h : Cosetal C) (hu : u ∈ C) {i : Eight} {H : Subgroup D} (hd : Determines C i H)
    (x y : D) (he : QuotientGroup.mk' (differences h hu) (singleSlot i x) =
      QuotientGroup.mk' (differences h hu) (singleSlot i y)) : Same H x y := by
  have hm : singleSlot i (x/y) * u ∈ C := by
    rw [← quotient_test h hu,map_mul,map_div,map_div,he,div_self',one_mul]
  have he' := hd _ hm _ hu (by
    intro j hj
    simp [singleSlot,hj])
  simpa [Same,singleSlot] using he'

end Pythagorean.Principal

