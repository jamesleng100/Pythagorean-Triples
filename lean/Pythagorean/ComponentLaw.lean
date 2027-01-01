import Pythagorean.ComponentLimits

/-!
# Projection of conditional kernels and preservation on another outer law

A pushforward identity for the kernels can be passed to the components
before quantifying over any test functions or any base events.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Relative
open scoped ProbabilityTheory

variable {X Y : Type} {U : MeasurableSpace Y} {V : MeasurableSpace X}
  [m : MeasurableSpace X] [n : MeasurableSpace Y]
  [StandardBorelSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν] {π : X → Y}

theorem project_kernel [StandardBorelSpace X] (hv : V ≤ m) (hu : U ≤ n)
    (hp : MeasurePreserving π μ ν) (hm : Measurable[V,U] π)
    (hl : PreservesLaw μ ν π V U) :
    ∀ᵐ x ∂μ, MeasurePreserving π (conditional μ hv x) (conditional ν hu (π x)) := by
  let L := conditional ν hu
  let K := conditional μ hv
  have he : ∀ᵐ x ∂μ, (K x).map π = L (π x) := by
    apply ae_ext
    intro A ha
    have hA := sample_meas ha
    let f := difference L A
    have hi := difference_integrable (μ := ν) L hA
    have hg := hp.integrable_comp_of_integrable hi
    have hz := (hl f hi (difference_centered hu hA)).condExp_zero hv hg
    have hconst := constant (μ := μ) hv ((mass_meas (μ := ν) hu hA).comp hm)
    filter_upwards [(local_mean hv hg).trans hz,hconst] with x hx hc
    have hh : (∫ y, ind (π ⁻¹' A) y - (L (π x)).real A ∂K x) = 0 := by
      refine Eq.trans ?_ hx
      apply integral_congr_ae
      filter_upwards [hc] with y hy
      have h₁ : ind (π ⁻¹' A) y = ind A (π y) := by
        by_cases hy : π y ∈ A <;> simp [ind,hy]
      exact congrArg₂ (· - ·) h₁ hy.symm
    rw [integral_sub (ind_integrable (hp.measurable hA)) (integrable_const _),
      ind_integral (hp.measurable hA),integral_const,probReal_univ,one_smul] at hh
    rw [Measure.real,Measure.map_apply hp.measurable hA]
    exact sub_eq_zero.mp hh
  exact he.mono fun _ h => ⟨hp.measurable,h⟩

variable {K : Kernel X X} [IsMarkovKernel K]

theorem preserves_fixed (hu : U ≤ n) (hs : K ∘ₘ μ = μ)
    (hp : MeasurePreserving π μ ν)
    (he : ∀ᵐ x ∂μ, MeasurePreserving π (K x) (conditional ν hu (π x))) :
    PreservesLaw μ ν π (fixed μ K) U := by
  intro f hf hz A ha
  have hi : ∀ᵐ y ∂ν, Integrable f (conditional ν hu y) := by
    simp only [value]
    exact hf.condExpKernel_ae
  have hh := (local_mean hu hf).trans (hz.condExp_zero hu hf)
  rw [integral_fixed hs ha (hp.integrable_comp_of_integrable hf)]
  apply integral_eq_zero_of_ae
  apply ae_restrict_of_ae
  filter_upwards [he,hp.quasiMeasurePreserving.ae hi,hp.quasiMeasurePreserving.ae hh]
    with x hx hi' hh'
  have hi'' : Integrable f ((K x).map π) := by rw [hx.map_eq]; exact hi'
  refine Eq.trans ?_ hh'
  simp only [Function.comp_apply]
  exact (integral_map hp.measurable.aemeasurable hi''.aestronglyMeasurable).symm.trans
    (by rw [hx.map_eq])

theorem measurable_fixed (hu : U ≤ n) (hp : MeasurePreserving π μ ν)
    (he : ∀ᵐ x ∂μ, MeasurePreserving π (K x) (conditional ν hu (π x))) :
    Measurable[fixed μ K,U] π := by
  intro A ha
  have hc := constant (μ := ν) hu (ind_meas (m := U) ha)
  refine ⟨hp.measurable (hu _ ha),?_⟩
  filter_upwards [he,hp.quasiMeasurePreserving.ae hc] with x hx hh
  filter_upwards [hx.quasiMeasurePreserving.ae hh] with y hy
  change π y ∈ A ↔ π x ∈ A
  by_cases h₁ : π y ∈ A <;> by_cases h₂ : π x ∈ A <;> simp [ind,h₁,h₂] at hy ⊢

end Pythagorean.Components

