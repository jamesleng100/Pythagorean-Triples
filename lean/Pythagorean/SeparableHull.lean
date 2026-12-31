import Pythagorean.IndependentClosures

/-!
# Relative separable closures in one ambient field
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Set

variable {E : Type} [Field E] {B L : Subfield E} {x : E}

def sep (B : Subfield E) := (separableClosure B E).toSubfield

theorem mem_sep : x ∈ sep B ↔ IsSeparable B x := Iff.rfl

theorem le_sep (B : Subfield E) : B ≤ sep B :=
  fun x hx => (separableClosure B E).algebraMap_mem ⟨x,hx⟩

theorem sep_le_constants (B : Subfield E) : sep B ≤ constants B :=
  fun _ h => mem_constants.mpr (mem_sep.mp h).isIntegral.isAlgebraic

theorem minpoly_dvd_large (h : B ≤ L) (x : E) :
    minpoly L x ∣ (minpoly B x).map (Subfield.inclusion h) := by
  apply minpoly.dvd
  rw [aeval_def,eval₂_map]
  exact minpoly.aeval B x

theorem sep_mono (h : B ≤ L) : sep B ≤ sep L := by
  intro x hx
  apply mem_sep.mpr
  exact Polynomial.Separable.of_dvd (Polynomial.Separable.map (mem_sep.mp hx)) (minpoly_dvd_large h x)

theorem sep_sep (B : Subfield E) : sep (sep B) = sep B := by
  refine le_antisymm ?_ (le_sep _)
  intro x hx
  change x ∈ separableClosure (separableClosure B E) E at hx
  rw [separableClosure.separableClosure_eq_bot] at hx
  obtain ⟨t,rfl⟩ := IntermediateField.mem_bot.mp hx
  exact t.property

theorem sep_trans (h : B ≤ sep L) : sep B ≤ sep L :=
  (sep_mono h).trans_eq (sep_sep L)

theorem map_sep (f : E →+* E) (h : ∀ x ∈ B, f x ∈ L) {x : E} (hx : x ∈ sep B) :
    f x ∈ sep L := by
  let g := (f.comp B.subtype).codRestrict L (fun a => h _ a.property)
  have hp : ((minpoly B x).map g).Separable := Polynomial.Separable.map (mem_sep.mp hx)
  apply mem_sep.mpr
  apply hp.of_dvd
  apply minpoly.dvd
  have he : (algebraMap L E).comp g = f.comp (algebraMap B E) := by ext; rfl
  rw [aeval_def,eval₂_map,he,← hom_eval₂]
  have hz := minpoly.aeval B x
  rw [aeval_def] at hz
  rw [hz,map_zero]

end Pythagorean.Faces

