import Pythagorean.CodeField
import Pythagorean.CodeSlot

/-!
# A posterior kernel measurable jointly in component and state

First disintegrate the graph of the whole coordinate, keeping the
component parameter free. Then average over the base fibre. This
avoids assuming the base sigma algebra itself countably generated.
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory ProbabilityTheory Filter Components MeasurableSpace Set
open scoped ProbabilityTheory ENNReal

variable {X Y : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [MeasurableSpace Y] (K : Kernel Y (Three X)) [IsMarkovKernel K]
  (μ : Measure X) [IsProbabilityMeasure μ] (hu : U ≤ m) (i : Position)

abbrev sliceLaw (i : Position) :=
  (K.map (fun z => (i.view z,z))).condKernel

abbrev posterior (μ : Measure X) [IsProbabilityMeasure μ] (hu : U ≤ m) (i : Position) :=
  sliceLaw K i ∘ₖ (Kernel.id ∥ₖ conditional μ hu)

theorem posterior_value (d : Y) (x : X) {R : Set (Three X)} (hr : MeasurableSet R) :
    (posterior K μ hu i (d,x)).real R =
      ∫ v, (sliceLaw K i (d,v)).real R ∂conditional μ hu x := by
  have he : posterior K μ hu i (d,x) =
      sliceLaw K i ∘ₘ ((Measure.dirac d).prod (conditional μ hu x)) := by
    rw [posterior,Kernel.comp_apply,Kernel.parallelComp_apply,Kernel.id_apply]
    rfl
  rw [he,real_mixture _ hr,Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable
    ((sliceLaw K i).measurable_coe hr).ennreal_toReal.aestronglyMeasurable

theorem posterior_mass (d : Y) {R : Set (Three X)} (hr : MeasurableSet R) :
    Measurable[U,inferInstance] (fun x => (posterior K μ hu i (d,x)).real R) := by
  simp only [posterior_value K μ hu i d _ hr]
  exact mean_meas hu (((sliceLaw K i).measurable_coe hr).ennreal_toReal.comp measurable_prodMk_left)

theorem posterior_local {d : Y} (h : MeasurePreserving i.view (K d) μ)
    {R : Set (Three X)} (hr : MeasurableSet R) {S : Set X} (hs : MeasurableSet[U] S) :
    (∫ x in S, (posterior K μ hu i (d,x)).real R ∂μ) = (K d).real (i.view ⁻¹' S ∩ R) := by
  let f (v : X) := (sliceLaw K i (d,v)).real R
  have hm : Measurable f :=
    ((sliceLaw K i).measurable_coe hr).ennreal_toReal.comp measurable_prodMk_left
  have hi : Integrable f μ :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  simp only [posterior_value K μ hu i d _ hr]
  exact (integral_congr_ae (ae_restrict_of_ae (local_mean hu hi))).trans
    ((setIntegral_condExp hu hi hs).trans (slice_mass K (view_meas i) h (hu _ hs) hr))

theorem posterior_eq {d : Y} (h : MeasurePreserving i.view (K d) μ) :
    ∀ᵐ x ∂μ, posterior K μ hu i (d,x) = slotLaw hu (K d) i x := by
  refine transfer_ae h ?_
  have he : ∀ᵐ y ∂K d, posterior K μ hu i (d,i.view y) = conditional (K d) (observed hu i) y := by
    apply Components.ae_ext
    intro R hR
    have hr := sample_meas hR
    let g (x : X) := (posterior K μ hu i (d,x)).real R
    have hm : Measurable[U,inferInstance] g := posterior_mass K μ hu i d hr
    have hg : Measurable g := hm.mono hu le_rfl
    have hi : Integrable g μ :=
      (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
    have hm' : Measurable[U.comap (i.view (X := X)),inferInstance] (g ∘ i.view) :=
      hm.comp (Measurable.of_comap_le le_rfl)
    refine EventuallyEq.trans ?_ (local_mass (observed hu i) hr).symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (observed hu i) (ind_integrable hr)
      (fun _ _ _ => (h.integrable_comp_of_integrable hi).integrableOn) ?_
      hm'.stronglyMeasurable.aestronglyMeasurable
    rintro _ ⟨S,hs,rfl⟩ _
    have ht : (∫ y in i.view ⁻¹' S, g (i.view y) ∂K d) = (K d).real (i.view ⁻¹' S ∩ R) := by
      rw [← setIntegral_map (hu _ hs) hg.aestronglyMeasurable h.measurable.aemeasurable,h.map_eq]
      exact posterior_local K μ hu i h hr hs
    rw [ind,setIntegral_indicator hr,setIntegral_const,smul_eq_mul,mul_one]
    exact ht
  filter_upwards [he] with y hy
  rwa [slot_at]

end Pythagorean.Codes

