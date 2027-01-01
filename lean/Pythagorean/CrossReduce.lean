import Pythagorean.CrossSquare

/-!
# Forgetting the full value of the shared cell

First separate a test into its expectation given the shared cell
and its residual. The residual is handled by the projection with
the full row revealed. The expectation only needs the projected
law of a single cell given the smaller field.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory MeasurableSpace Filter Set Relative
open scoped ProbabilityTheory

variable {X Y Z : Type} {V : MeasurableSpace X} {W R : MeasurableSpace Y} {U : MeasurableSpace Z}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] [k : MeasurableSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {ρ : Measure Z} {π : X → Y} {τ : Y → Z}

theorem weaken (hu : U ≤ k) (hp : MeasurePreserving π μ ν) (ht : MeasurePreserving τ ν ρ)
    (h₁ : PreservesLaw μ ν π V (k.comap τ))
    (h₂ : PreservesLaw μ ρ (τ ∘ π) V U) : PreservesLaw μ ν π V (U.comap τ) := by
  intro f hf hz
  let p := ν[f | k.comap τ]
  have hP : Integrable p ν := integrable_condExp
  have hm : Measurable[k.comap τ,inferInstance] p := stronglyMeasurable_condExp.measurable
  obtain ⟨g,hg,he⟩ := hm.exists_eq_measurable_comp
  have hg' : Integrable g ρ := by
    rw [← ht.map_eq]
    exact (integrable_map_measure hg.aestronglyMeasurable ht.measurable.aemeasurable).mpr
      (he ▸ hP)
  have hgc : Centered ρ U g := by
    intro E hE
    have hm' := hu E hE
    rw [← ht.map_eq,setIntegral_map hm' hg.aestronglyMeasurable ht.measurable.aemeasurable]
    change (∫ y in τ ⁻¹' E, (g ∘ τ) y ∂ν) = 0
    rw [← he]
    exact (setIntegral_condExp ht.measurable.comap_le hf
      (show MeasurableSet[k.comap τ] (τ ⁻¹' E) from ⟨E,hm',rfl⟩)).trans
      (hz _ ⟨E,hE,rfl⟩)
  have hpc : Centered ν (k.comap τ) (f-p) := by
    intro D hD
    rw [integral_sub' hf.integrableOn hP.integrableOn]
    exact sub_eq_zero.mpr (setIntegral_condExp ht.measurable.comap_le hf hD).symm
  intro E hE
  have h := h₁ _ (hf.sub hP) hpc E hE
  change (∫ x in E, ((f ∘ π) - (p ∘ π)) x ∂μ) = 0 at h
  rw [integral_sub' (hp.integrable_comp_of_integrable hf).integrableOn
    (hp.integrable_comp_of_integrable hP).integrableOn,he] at h
  exact (sub_eq_zero.mp h).trans (h₂ _ hg' hgc E hE)

theorem intersection_state (hv : V ≤ m) (hp : MeasurePreserving π μ ν)
    (ht : MeasurePreserving τ ν ρ)
    (hw : W ≤ R) (hr : R ≤ n)
    (h₁ : PreservesLaw μ ν π V W) (h₂ : PreservesLaw ν ρ τ R U) :
    PreservesLaw μ ρ (τ ∘ π) (joint V R π) U := by
  intro f hf hz
  exact h₁.centered_joint hv hw hr hp (ht.integrable_comp_of_integrable hf) (h₂ _ hf hz)

end Pythagorean.Components

