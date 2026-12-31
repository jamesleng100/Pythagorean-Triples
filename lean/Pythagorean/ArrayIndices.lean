import Pythagorean.UnsignedLine

/-!
# Integer directions in a product of lattice axes
-/

namespace Pythagorean.Faces

open Function Set

abbrev Position (I : Type) := I → Axis

variable {I E : Type} [DecidableEq I] {i j : I} {v : Position I} {a b : Axis}

def Live (v : Position I) := ∀ i, v i ≠ 0
def Away (v : Position I) (i : I) := ∀ j, j ≠ i → v j ≠ 0

omit [DecidableEq I] in
theorem Live.away (h : Live v) (i : I) : Away v i := fun j _ => h j

theorem valid_update : Live (update v i a) ↔ Away v i ∧ a ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · simpa only [update_of_ne hj] using h j
    simpa using h i
  rintro ⟨h,ha⟩ j
  by_cases hj : j = i
  · subst j
    simpa
  simpa only [update_of_ne hj] using h j hj

theorem Live.update (h : Live v) (i : I) (ha : a ≠ 0) : Live (Function.update v i a) :=
  valid_update.mpr ⟨h.away i,ha⟩

def slice (Z : Position I → Set E) (v : Position I) (i : I) :=
  fun a => Z (update v i a)

def plane (Z : Position I → Set E) (v : Position I) (i j : I) :=
  fun a b => Z (update (update v i a) j b)

theorem plane_left (Z : Position I → Set E) (v : Position I) (h : i ≠ j) (a b : Axis) :
    plane Z v i j a b = slice Z (update v j b) i a := by
  unfold plane slice
  rw [update_comm h]

theorem update_twice (h : i ≠ j) :
    update (update v i a) j b = update (update v j b) i a := by rw [update_comm h]

theorem unsigned_off {Z : Position I → Set E}
    (hz : ∀ u, ¬ Live u → Z u = ∅) (h : ¬ Away v i) (a : Axis) :
    slice Z v i a = ∅ :=
  hz _ fun hv => h (valid_update.mp hv).1

end Pythagorean.Faces

