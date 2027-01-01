import Pythagorean.ExtractFibre
import Pythagorean.ExtractSample

/-!
# Representing the two variable slots and conditioning the integral
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

open ContinuousLinearMap

variable {J : Joining μ} {C : Set X} {f g : X → ℂ}

theorem form_congr (J : Joining μ) (C : Set X) {f' g' : X → ℂ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : form J.law C f g = form J.law C f' g' := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (J.fst.quasiMeasurePreserving.ae hf),
    ae_restrict_of_ae (J.snd.quasiMeasurePreserving.ae hg)] with y hy ht
  rw [hy,ht]

theorem mid_test (J : Joining μ) (hC : MeasurableSet C) (hf : Disk m f) :
    ∃ a : Space μ, ∀ w : Space μ, ⟪a,w⟫_ℂ = form J.law C f w := by
  obtain ⟨v,hv,_⟩ := hf.star.rep (μ := μ)
  refine ⟨((Cross.block J.fst J.snd (J.thd.measurable hC))†) v,fun w => ?_⟩
  rw [adjoint_inner_left,block_inner,form]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (J.fst.quasiMeasurePreserving.ae hv)] with y hy
  rw [coeff,hy,starRingEnd_self_apply]

theorem left_test (J : Joining μ) (hC : MeasurableSet C) (hg : Disk m g) :
    ∃ a : Space μ, ∀ w : Space μ, ⟪a,w⟫_ℂ = form J.law C w g := by
  obtain ⟨v,hv,_⟩ := hg.star.rep (μ := μ)
  refine ⟨((Cross.block J.snd J.fst (J.thd.measurable hC))†) v,fun w => ?_⟩
  rw [adjoint_inner_left,block_inner,form]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (J.snd.quasiMeasurePreserving.ae hv)] with y hy
  rw [coeff,hy,starRingEnd_self_apply,mul_comm]

theorem product_integrable (J : Joining μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y => f (left y) * g (mid y)) J.law := by
  have hh : MemLp (fun x => conj (f x)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)]
    simp only [Complex.norm_conj]
    exact (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  apply (coeff_integrable J.fst J.snd (hh.toLp _) (hg.toLp _)).congr
  filter_upwards [J.fst.quasiMeasurePreserving.ae hh.coeFn_toLp,
    J.snd.quasiMeasurePreserving.ae hg.coeFn_toLp] with y hy ht
  rw [coeff,hy,ht,starRingEnd_self_apply]

variable [StandardBorelSpace X]

abbrev ambient (X : Type) [MeasurableSpace X] : MeasurableSpace (Three X) := inferInstance

theorem form_average (J : Joining μ) {W : MeasurableSpace (Three X)} (hw : W ≤ ambient X)
    (hC : MeasurableSet C) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    letI : MeasurableSpace (Three X) := ambient X
    form J.law C f g = ∫ y, form (conditional J.law hw y) C f g ∂J.law := by
  letI : MeasurableSpace (Three X) := ambient X
  let S := (right ⁻¹' C : Set (Three X))
  let F (y : Three X) := f (left y) * g (mid y)
  have hs : MeasurableSet S := J.thd.measurable hC
  have hi : Integrable (S.indicator F) J.law := (product_integrable J hf hg).indicator hs
  have he := integral_on hw (S := univ) MeasurableSet.univ hi.integrableOn
  simp only [Measure.restrict_univ,integral_indicator hs] at he
  exact he

theorem disk_mem (hf : Disk m f) : MemLp f 2 μ :=
  MemLp.of_bound hf.meas.aestronglyMeasurable 1 (Eventually.of_forall hf.bound)

end Pythagorean.Extraction

