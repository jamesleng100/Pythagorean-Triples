import Pythagorean.ComponentBase

/-!
# Detecting the component base by countably many centred indicators
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set
open scoped ProbabilityTheory ENNReal

variable {X : Type} [m : MeasurableSpace X] {μ : Measure X} {K : Kernel X X} {A : Set X}

def difference (K : Kernel X X) (A : Set X) (x : X) := ind A x - (K x).real A

theorem difference_meas (K : Kernel X X) (ha : MeasurableSet A) : Measurable (difference K A) :=
  (ind_meas ha).sub (K.measurable_coe ha).ennreal_toReal

variable [IsMarkovKernel K] [IsProbabilityMeasure μ]

theorem mass_range (K : Kernel X X) [IsMarkovKernel K] (A : Set X) (x : X) :
    (K x).real A ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩

theorem difference_bound (K : Kernel X X) [IsMarkovKernel K] (A : Set X) (x : X) :
    |difference K A x| ≤ 1 := by
  obtain ⟨hl,hr⟩ := mass_range K A x
  by_cases hx : x ∈ A
  · simp only [difference,ind,indicator_of_mem hx,abs_le]
    constructor <;> linarith
  simp only [difference,ind,indicator_of_notMem hx,abs_le]
  constructor <;> linarith

theorem difference_integrable (K : Kernel X X) [IsMarkovKernel K] (ha : MeasurableSet A) :
    Integrable (difference K A) μ :=
  (integrable_const (1:ℝ)).mono' (difference_meas K ha).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact difference_bound K A x)

theorem test_formula (K : Kernel X X) [IsMarkovKernel K] {B : Set X} (hb : MeasurableSet B) :
    (∫ x in A, difference K B x ∂μ) = (μ.restrict A).real B - (K ∘ₘ μ.restrict A).real B := by
  have hi : Integrable (fun x => (K x).real B) μ :=
    (integrable_const (1:ℝ)).mono' (K.measurable_coe hb).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact (mass_range K B x).2)
  rw [real_mixture K hb,← ind_integral hb]
  exact integral_sub (ind_integrable hb).integrableOn hi.integrableOn

variable [CountablyGenerated X]

theorem restriction_of_tests
    (hz : ∀ B ∈ samples X, (∫ x in A, difference K B x ∂μ) = 0) :
    K ∘ₘ μ.restrict A = μ.restrict A := by
  apply ext
  intro B hb
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (sub_eq_zero.mp ((test_formula K (sample_meas hb)).symm.trans (hz B hb))).symm

theorem fixed_of_tests (hs : K ∘ₘ μ = μ) (ha : MeasurableSet A)
    (hz : ∀ B ∈ samples X, (∫ x in A, difference K B x ∂μ) = 0) :
    MeasurableSet[fixed μ K] A := by
  have hA := restriction_of_tests hz
  have hAc : K ∘ₘ μ.restrict Aᶜ = μ.restrict Aᶜ := by
    apply restriction_of_tests
    intro B hb
    have hm := sample_meas hb
    rw [setIntegral_compl ha (difference_integrable K hm),hz B hb,sub_zero]
    rw [← setIntegral_univ,test_formula K hm,Measure.restrict_univ,hs,sub_self]
  have h₁ : ∀ᵐ x ∂μ, x ∈ A → ∀ᵐ y ∂K x, y ∈ A := by
    apply (ae_restrict_iff' ha).mp
    apply Measure.ae_ae_of_ae_comp
    rw [hA]
    exact ae_restrict_mem ha
  have h₂ : ∀ᵐ x ∂μ, x ∈ Aᶜ → ∀ᵐ y ∂K x, y ∈ Aᶜ := by
    apply (ae_restrict_iff' ha.compl).mp
    apply Measure.ae_ae_of_ae_comp
    rw [hAc]
    exact ae_restrict_mem ha.compl
  refine ⟨ha,?_⟩
  filter_upwards [h₁,h₂] with x h₁ h₂
  by_cases hx : x ∈ A
  · exact (h₁ hx).mono fun _ hy => iff_of_true hy hx
  exact (h₂ hx).mono fun _ hy => iff_of_false hy hx

end Pythagorean.Components

