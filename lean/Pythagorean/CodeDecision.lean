import Pythagorean.CodeMatch
import Pythagorean.CrossLift

/-!
# Three agreeing events, two independent

No regularity of the events is needed for the first lemma.
For applications with varying events we record the measurable
two-alternative formulation separately.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory Filter Components

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def Decision (ν ρ σ : Measure Y) (p q r : Y → Prop) : Prop :=
  ((∀ᵐ y ∂ν, p y) ∧ (∀ᵐ y ∂ρ, q y) ∧ (∀ᵐ y ∂σ, r y)) ∨
  ((∀ᵐ y ∂ν, ¬ p y) ∧ (∀ᵐ y ∂ρ, ¬ q y) ∧ (∀ᵐ y ∂σ, ¬ r y))

theorem independent_decision [StandardBorelSpace X] [StandardBorelSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν ρ σ : Measure Y} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ]
    {f g h : X → Y} {p q r : Y → Prop}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ρ) (hh : MeasurePreserving h μ σ)
    (hfg : MeasurePreserving (fun x => (f x,g x)) μ (ν.prod ρ))
    (he : ∀ᵐ x ∂μ, (p (f x) ↔ q (g x)) ∧ (p (f x) ↔ r (h x))) :
    Decision ν ρ σ p q r := by
  have ha : ∀ᵐ y ∂ν.prod ρ, p y.1 ↔ q y.2 := transfer_ae hfg (he.mono fun _ hx => hx.1)
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod ha).exists
  have hb := hg.quasiMeasurePreserving.ae hy
  by_cases h₀ : p y
  · refine Or.inl ⟨transfer_ae hf ?_,hy.mono (fun _ h => h.mp h₀),transfer_ae hh ?_⟩
    · filter_upwards [he,hb] with x hx ht
      exact hx.1.mpr (ht.mp h₀)
    filter_upwards [he,hb] with x hx ht
    exact hx.2.mp (hx.1.mpr (ht.mp h₀))
  refine Or.inr ⟨transfer_ae hf ?_,hy.mono (fun _ h hq => h₀ (h.mpr hq)),transfer_ae hh ?_⟩
  · filter_upwards [he,hb] with x hx ht hp
    exact h₀ (ht.mpr (hx.1.mp hp))
  filter_upwards [he,hb] with x hx ht hr
  exact h₀ (ht.mpr (hx.1.mp (hx.2.mpr hr)))

theorem decision_meas {ν ρ σ : Z → Measure Y} [∀ z, IsProbabilityMeasure (ν z)]
    [∀ z, IsProbabilityMeasure (ρ z)] [∀ z, IsProbabilityMeasure (σ z)]
    {p q r : Z → Y → Prop} (hν : Measurable ν) (hρ : Measurable ρ) (hσ : Measurable σ)
    (hp : MeasurableSet {v : Z × Y | p v.1 v.2}) (hq : MeasurableSet {v : Z × Y | q v.1 v.2})
    (hr : MeasurableSet {v : Z × Y | r v.1 v.2}) :
    MeasurableSet {z | Decision (ν z) (ρ z) (σ z) (p z) (q z) (r z)} :=
  ((ae_meas hν (p := p) hp).inter ((ae_meas hρ (p := q) hq).inter (ae_meas hσ (p := r) hr))).union
    ((ae_meas hν (p := fun z y => ¬ p z y) hp.compl).inter
      ((ae_meas hρ (p := fun z y => ¬ q z y) hq.compl).inter
        (ae_meas hσ (p := fun z y => ¬ r z y) hr.compl)))

end Pythagorean.Codes

