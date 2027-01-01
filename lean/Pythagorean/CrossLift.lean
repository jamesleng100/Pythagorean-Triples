import Mathlib

/-!
# Passing arbitrary almost sure statements through a factor

The assertion on the target need not be a measurable predicate.
Disintegrate the graph measure and lift back to a typical point
in the source. This is useful for operator equalities with no
chosen measurable structure on an operator space.
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} {π : X → Y}

theorem image_ae (hp : MeasurePreserving π μ ν) {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ y ∂ν, ∃ x, π x = y ∧ p x := by
  letI : Nonempty X := ⟨h.exists.choose⟩
  let g : X → Y × X := fun x => (π x,x)
  have hg : Measurable g := hp.measurable.prodMk measurable_id
  let ρ := μ.map g
  have hf : ρ.fst = ν := (Measure.map_map measurable_fst hg).trans hp.map_eq
  have hs : MeasurePreserving Prod.snd ρ μ :=
    ⟨measurable_snd,(Measure.map_map measurable_snd hg).trans Measure.map_id⟩
  have he : ∀ᵐ z ∂ρ, π z.2 = z.1 :=
    (ae_map_iff hg.aemeasurable
      (measurableSet_eq_fun (hp.measurable.comp measurable_snd) measurable_fst)).mpr
        (Eventually.of_forall fun _ => rfl)
  have hh : ∀ᵐ z ∂ρ.fst ⊗ₘ ρ.condKernel, π z.2 = z.1 ∧ p z.2 := by
    rw [Measure.compProd_fst_condKernel]
    exact he.and (hs.quasiMeasurePreserving.ae h)
  rw [← hf]
  filter_upwards [Measure.ae_ae_of_ae_compProd hh] with y hy
  exact hy.exists

theorem transfer_ae (hp : MeasurePreserving π μ ν) {p : Y → Prop}
    (h : ∀ᵐ x ∂μ, p (π x)) : ∀ᵐ y ∂ν, p y := by
  filter_upwards [image_ae hp h] with y hy
  obtain ⟨x,rfl,hx⟩ := hy
  exact hx

end Pythagorean.Components

