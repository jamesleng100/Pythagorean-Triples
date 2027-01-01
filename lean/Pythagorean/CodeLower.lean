import Pythagorean.CrossSample

/-!
# Keeping a choice measurable over the conditioning field

Embed the standard Borel target into the reals and condition that
coordinate. On a fibre with a forced choice it is constant, and
the measurable extension of the inverse recovers the choice.
-/

noncomputable section

namespace Pythagorean.Codes

open Filter MeasureTheory MeasurableSpace Components

variable {Y Z : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
    [StandardBorelSpace Y] [n : MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {ρ : Measure Y} [IsProbabilityMeasure ρ]

theorem read_base (ρ : Measure Y) [IsProbabilityMeasure ρ] (hu : U ≤ m) {f : Y → Z}
    (hf : Measurable f) :
    ∃ g : Y → Z, Measurable[U,n] g ∧
      ∀ y z, (∀ᵐ v ∂conditional ρ hu y, f v = z) → g y = z := by
  obtain ⟨r,hr,he⟩ := (measurableEmbedding_embeddingReal Z).exists_measurable_extend
    measurable_id (fun _ => inferInstance)
  let b (y : Y) := ∫ v, embeddingReal Z (f v) ∂conditional ρ hu y
  have hb : Measurable[U,inferInstance] b := mean_meas hu ((measurable_embeddingReal Z).comp hf)
  refine ⟨r ∘ b,hr.comp hb,?_⟩
  intro y z hz
  have hs : b y = embeddingReal Z z := by
    have ha : (fun v => embeddingReal Z (f v)) =ᵐ[conditional ρ hu y]
        fun _ => embeddingReal Z z := hz.mono fun _ h => congrArg _ h
    unfold b
    rw [integral_congr_ae ha,integral_const,probReal_univ,one_smul]
  rw [Function.comp_apply,hs]
  exact congrFun he z

theorem lower_selection (hu : U ≤ m) {r : Y → Z → Prop} {f : Y → Z}
    (hf : Measurable f) (h : ∀ᵐ y ∂ρ, ∀ z, r y z → f y = z)
    (hl : ∀ᵐ y ∂ρ, ∀ᵐ v ∂conditional ρ hu y, ∀ z, r y z → r v z) :
    ∃ g : Y → Z, Measurable[U,n] g ∧ ∀ᵐ y ∂ρ, ∀ z, r y z → g y = z := by
  obtain ⟨g,hg,he⟩ := read_base ρ hu hf
  refine ⟨g,hg,?_⟩
  filter_upwards [hl,passes hu h] with y hy hv z hz
  exact he y z ((hy.and hv).mono fun _ ht => ht.2 z (ht.1 z hz))

omit [Nonempty Z] in
theorem known_law (hu : U ≤ m) {ν : Y → Measure Z} [∀ y, IsProbabilityMeasure (ν y)]
    (hm : ∀ S ∈ samples Z, Measurable[U,inferInstance] (fun y => (ν y).real S)) :
    ∀ᵐ y ∂ρ, ∀ᵐ v ∂conditional ρ hu y, ν v = ν y := by
  letI : Countable (samples Z) := (samples_countable Z).to_subtype
  have hh (s : samples Z) : ∀ᵐ y ∂ρ, ∀ᵐ v ∂conditional ρ hu y, (ν v).real s.val = (ν y).real s.val :=
    known hu (hm _ s.property)
  filter_upwards [ae_all_iff.mpr hh] with y hy
  filter_upwards [ae_all_iff.mpr hy] with v hv
  exact Components.ext fun S hS => (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _)).mp (hv ⟨S,hS⟩)

end Pythagorean.Codes

