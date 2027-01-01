import Pythagorean.SatingKernel
import Pythagorean.ComponentRefine

/-!
# Sampling over known coordinates

Conditioning on one variable fixes its value and leaves an
independent variable with exactly its original distribution.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory Filter Set MeasurableSpace Relative
open scoped ENNReal ProbabilityTheory

variable {X Y Z : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  [n : MeasurableSpace Y] [k : MeasurableSpace Z] [StandardBorelSpace X]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {π : X → Y} {σ : X → Z}

theorem known (hu : U ≤ m) (hp : Measurable[U,n] π) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, π y = π x := by
  have he : joint U n π = U := le_antisymm
    (joint_le (m := U) le_rfl le_rfl hp) (base_le _ _ _)
  have hh := adjoin_coordinate (μ := μ) hu (hp.mono hu le_rfl)
  have ht : ∀ (V : MeasurableSpace X) (hv : V ≤ m), letI : MeasurableSpace X := m; V = U →
      (∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hv x, π y = π x) →
      ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, π y = π x := by
    rintro _ _ rfl h
    exact h
  exact ht _ (joint_le hu le_rfl (hp.mono hu le_rfl)) he hh

theorem independent_conditional
    (h : MeasurePreserving (fun x => (π x,σ x)) μ (ν.prod ρ)) :
    ∀ᵐ x ∂μ, MeasurePreserving π (conditional μ h.measurable.snd.comap_le x) ν := by
  have hp : MeasurePreserving π μ ν := measurePreserving_fst.comp h
  have hs : MeasurePreserving σ μ ρ := measurePreserving_snd.comp h
  have hu := hs.measurable.comap_le
  have he : ∀ᵐ x ∂μ, (conditional μ hu x).map π = ν := by
    apply ae_ext
    intro A ha
    have hm := sample_meas ha
    have hm' := hp.measurable hm
    simp only [Measure.real,Measure.map_apply hp.measurable hm]
    refine (local_mass hu hm').trans (EventuallyEq.symm ?_)
    refine ae_eq_condExp_of_forall_setIntegral_eq hu (ind_integrable hm')
      (fun _ _ _ => (integrable_const _).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable
    rintro _ ⟨B,hB,rfl⟩ _
    have hv : μ.real (σ ⁻¹' B) = ρ.real B :=
      congrArg ENNReal.toReal (hs.measure_preimage hB.nullMeasurableSet)
    have hw : μ.real ((π ⁻¹' A) ∩ (σ ⁻¹' B)) = ν.real A * ρ.real B := by
      change (μ ((fun x => (π x,σ x)) ⁻¹' (A ×ˢ B))).toReal = _
      rw [h.measure_preimage (hm.prod hB).nullMeasurableSet,Measure.prod_prod,ENNReal.toReal_mul]
      rfl
    rw [setIntegral_const,smul_eq_mul,ind,setIntegral_indicator hm',setIntegral_const,smul_eq_mul,
      mul_one,inter_comm,hv,hw,mul_comm]
    rfl
  exact he.mono fun _ hx => ⟨hp.measurable,hx⟩

end Pythagorean.Components

