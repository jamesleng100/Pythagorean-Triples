import Pythagorean.Relative
import Pythagorean.Centered

/-!
# Sampling an independent point over a factor

Given a reference point on R projecting to Y, sample a second Y-point
from the conditional law over U. We prove both marginals and the defining
conditional integral identity. The ordered extension will play the role of R.
-/

noncomputable section

namespace Pythagorean.Copy

open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

variable {R Y : Type*} {U : MeasurableSpace Y} [m : MeasurableSpace R]
  [n : MeasurableSpace Y] [StandardBorelSpace Y]
  {η : Measure R} {μ : Measure Y} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
  {π : R → Y}

structure Base (η : Measure R) (μ : Measure Y) (π : R → Y) (U : MeasurableSpace Y) : Prop where
  le : U ≤ n
  proj : letI : MeasurableSpace Y := n
         MeasurePreserving π η μ

variable (h : Base η μ π U)

omit [StandardBorelSpace Y] [IsProbabilityMeasure η] [IsProbabilityMeasure μ] in
theorem Base.measurable (h : Base η μ π U) : Measurable[m,U] π :=
  h.proj.measurable.mono le_rfl h.le

def Base.kernel (h : Base η μ π U) : Kernel R Y :=
  Kernel.comap (condExpKernel μ U) π h.measurable

instance Base.markov (h : Base η μ π U) : IsMarkovKernel h.kernel := by
  unfold Base.kernel
  infer_instance

def Base.law (h : Base η μ π U) := η ⊗ₘ h.kernel

instance Base.probability (h : Base η μ π U) : IsProbabilityMeasure h.law := by
  unfold Base.law
  infer_instance

theorem Base.first (h : Base η μ π U) : MeasurePreserving Prod.fst h.law η :=
  ⟨measurable_fst,Measure.fst_compProd η h.kernel⟩

omit [IsProbabilityMeasure η] in
theorem Base.kernel_integral (h : Base η μ π U) {f : Y → ℝ} (hf : Integrable f μ) :
    (fun w => ∫ y, f y ∂h.kernel w) =ᵐ[η] (μ[f | U]) ∘ π := by
  have he : ∀ᵐ w ∂η, (μ[f | U]) (π w) = ∫ y, f y ∂condExpKernel μ U (π w) :=
    h.proj.quasiMeasurePreserving.ae (condExp_ae_eq_integral_condExpKernel h.le hf)
  filter_upwards [he] with w hw
  rw [Base.kernel,Kernel.comap_apply]
  exact hw.symm

theorem Base.rectangle (h : Base η μ π U) {A : Set R} {B : Set Y}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    h.law.real (A ×ˢ B) =
      ∫ w in A, (μ[B.indicator (fun _ => (1:ℝ)) | U]) (π w) ∂η := by
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_const _).indicator hb
  have hc : IntegrableOn (fun _ : R × Y => (1:ℝ)) (A ×ˢ B) (η ⊗ₘ h.kernel) :=
    (integrable_const _).integrableOn
  have he := Measure.setIntegral_compProd ha hb hc
  rw [setIntegral_const,smul_eq_mul,mul_one] at he
  refine he.trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [h.kernel_integral hf] with w hw
  exact (integral_indicator hb).symm.trans hw

theorem Base.second (h : Base η μ π U) : MeasurePreserving Prod.snd h.law μ := by
  refine ⟨measurable_snd,?_⟩
  ext B hb
  rw [Measure.map_apply measurable_snd hb]
  have he : Prod.snd ⁻¹' B = (univ : Set R) ×ˢ B := by ext; simp
  rw [he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change h.law.real _ = μ.real _
  rw [h.rectangle MeasurableSet.univ hb,setIntegral_univ]
  let f := B.indicator (fun _ => (1:ℝ))
  have hφ : Measurable (μ[f | U]) :=
    stronglyMeasurable_condExp.measurable.mono h.le le_rfl
  have e := integral_map (μ := η) (φ := π) (f := μ[f | U]) h.proj.measurable.aemeasurable
    hφ.aestronglyMeasurable
  rw [h.proj.map_eq,integral_condExp h.le] at e
  refine e.symm.trans ?_
  rw [show f = B.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator hb,
    setIntegral_const,smul_eq_mul,mul_one]

theorem Base.test (h : Base η μ π U) {A : Set R} (ha : MeasurableSet A)
    {f : Y → ℝ} (hf : Integrable f μ) :
    (∫ t in Prod.fst ⁻¹' A, f t.2 ∂h.law) = ∫ w in A, (μ[f | U]) (π w) ∂η := by
  have he : (Prod.fst ⁻¹' A : Set (R × Y)) = A ×ˢ univ := by ext; simp
  rw [he]
  have hi : IntegrableOn (fun t : R × Y => f t.2) (A ×ˢ univ) (η ⊗ₘ h.kernel) :=
    (h.second.integrable_comp_of_integrable hf).integrableOn
  refine (Measure.setIntegral_compProd ha MeasurableSet.univ hi).trans ?_
  simp only [setIntegral_univ]
  exact integral_congr_ae (ae_restrict_of_ae (h.kernel_integral hf))

abbrev firstFactor (R Y : Type*) [m : MeasurableSpace R] : MeasurableSpace (R × Y) :=
  m.comap Prod.fst

theorem Base.preservesLaw (h : Base η μ π U) :
    Relative.PreservesLaw h.law μ Prod.snd (firstFactor R Y) U := by
  rintro f hf hc _ ⟨A,ha,rfl⟩
  change (∫ t in Prod.fst ⁻¹' A, f t.2 ∂h.law) = 0
  rw [h.test ha hf]
  exact setIntegral_eq_zero_of_ae_eq_zero
    ((h.proj.quasiMeasurePreserving.ae (hc.condExp_zero h.le hf)).mono fun _ hv _ => hv)

end Pythagorean.Copy

