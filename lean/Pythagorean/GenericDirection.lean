import Pythagorean.IndexIndependence

/-!
# Generic integral directions in dimension three

Iterated cofinite filters avoid every rational affine plane, commute
with translations in the required sense, and are invariant under negation.
-/

namespace Pythagorean.Faces

open Filter

abbrev Axis := Fin 3 → ℤ

def directions : Filter Axis :=
  Filter.map (fun t : ℤ × ℤ × ℤ => ![t.1,t.2.1,t.2.2])
    (cofinite.curry (cofinite.curry cofinite))

theorem directions_iff {U : Axis → Prop} :
    (∀ᶠ v in directions, U v) ↔
      ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, ∀ᶠ z in cofinite, U ![x,y,z] := Iff.rfl

theorem directions_nontrivial : NeBot directions := by
  constructor
  intro h
  have ht : ∀ᶠ _ in directions, False := by rw [h]; simp
  obtain ⟨_,h₁⟩ := (directions_iff.mp ht).exists
  obtain ⟨_,h₂⟩ := h₁.exists
  exact h₂.exists.choose_spec

attribute [instance] directions_nontrivial

theorem directions_shift (a : Axis) : Tendsto (fun x => a+x) directions directions := by
  refine tendsto_def.mpr fun s hs => ?_
  change ∀ᶠ x in directions, a+x ∈ s
  have h := directions_iff.mp (show ∀ᶠ v in directions, v ∈ s from hs)
  have ht (i : Fin 3) : Tendsto (fun x : ℤ => a i+x) cofinite cofinite :=
    Function.Injective.tendsto_cofinite (fun _ _ => add_left_cancel)
  rw [directions_iff]
  filter_upwards [(ht 0).eventually h] with x hx
  filter_upwards [(ht 1).eventually hx] with y hy
  filter_upwards [(ht 2).eventually hy] with z hz
  have he : a + ![x,y,z] = ![a 0+x,a 1+y,a 2+z] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact hz

theorem directions_neg : Tendsto (fun x => -x) directions directions := by
  refine tendsto_def.mpr fun s hs => ?_
  change ∀ᶠ x in directions, -x ∈ s
  have h := directions_iff.mp (show ∀ᶠ v in directions, v ∈ s from hs)
  have ht : Tendsto (fun x : ℤ => -x) cofinite cofinite :=
    Function.Injective.tendsto_cofinite neg_injective
  rw [directions_iff]
  filter_upwards [ht.eventually h] with x hx
  filter_upwards [ht.eventually hx] with y hy
  filter_upwards [ht.eventually hy] with z hz
  have he : -![x,y,z] = ![-x,-y,-z] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact hz

theorem directions_linear {i j k : ℤ} (h : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0) :
    ∀ᶠ v in directions, i*v 0 + j*v 1 + k*v 2 ≠ 0 := by
  rw [directions_iff]
  change ∀ᶠ x : ℤ in cofinite, ∀ᶠ y : ℤ in cofinite, ∀ᶠ z : ℤ in cofinite, i*x + j*y + k*z ≠ 0
  by_cases hk : k ≠ 0
  · exact Eventually.of_forall fun x => Eventually.of_forall fun y =>
      (Function.Injective.tendsto_cofinite (f := fun z => i*x + j*y + k*z)
        (fun _ _ he => mul_left_cancel₀ hk (add_left_cancel he))).eventually (eventually_cofinite_ne 0)
  rw [not_ne_iff.mp hk]
  simp only [zero_mul,add_zero]
  by_cases hj : j ≠ 0
  · refine Eventually.of_forall fun x => ?_
    have ht : Tendsto (fun y => i*x + j*y) cofinite cofinite :=
      Function.Injective.tendsto_cofinite (fun _ _ he => mul_left_cancel₀ hj (add_left_cancel he))
    exact (ht.eventually (eventually_cofinite_ne 0)).mono fun _ hy => Eventually.of_forall fun _ => hy
  rw [not_ne_iff.mp hj]
  simp only [zero_mul,add_zero]
  have hi : i ≠ 0 := h.resolve_right (not_or.mpr ⟨hj,hk⟩)
  exact (eventually_cofinite_ne 0).mono fun _ hx => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => mul_ne_zero hi hx

end Pythagorean.Faces

