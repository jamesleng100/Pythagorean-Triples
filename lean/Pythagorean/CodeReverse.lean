import Pythagorean.CodeSlot
import Pythagorean.CodeMatch

/-!
# Reversing the two conditionally independent draws at a state
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory ProbabilityTheory Filter Components MeasurableSpace

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
    {hu : U ≤ m} {ν ρ : Measure (Three X)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {μ : Measure X} {i k : Position} {R : Three X → Three X → Prop}

theorem independent_draws (hi : MeasurePreserving i.view ν μ)
    (h : ∀ᵐ y ∂ν, ∀ᵐ z ∂slotLaw hu ρ k (i.view y), R y z) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂slotLaw hu ν i x, ∀ᵐ z ∂slotLaw hu ρ k x, R y z := by
  have he := slot_same hu hi (K := slotLaw hu ρ k) (fun _ hs => slot_mass hu ρ k (sample_meas hs))
  filter_upwards [he,draw hu hi h] with x hx hy
  filter_upwards [hx,hy] with y h₁ h₂
  rwa [h₁] at h₂

theorem reverse_draws (hi : MeasurePreserving i.view ν μ) (hk : MeasurePreserving k.view ρ μ)
    (hm : MeasurableSet {p : Three X × Three X | R p.1 p.2})
    (h : ∀ᵐ y ∂ν, ∀ᵐ z ∂slotLaw hu ρ k (i.view y), R y z) :
    ∀ᵐ z ∂ρ, ∀ᵐ y ∂slotLaw hu ν i (k.view z), R y z := by
  have hc : MeasurableSet {z | ∀ᵐ y ∂slotLaw hu ν i (k.view z), R y z} :=
    ae_meas (ν := fun z => slotLaw hu ν i (k.view z)) ((slotLaw hu ν i).measurable.comp (view_meas k))
      (p := fun z y => R y z) (measurable_swap hm)
  have he := slot_same hu hk (K := slotLaw hu ν i) (fun _ hs => slot_mass hu ν i (sample_meas hs))
  refine reassemble hu hk hc ?_
  filter_upwards [independent_draws hi h,he] with x hx ht
  filter_upwards [(Measure.ae_ae_comm hm).mp hx,ht] with z hz hz'
  rwa [hz']

end Pythagorean.Codes

