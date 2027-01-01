import Pythagorean.ComponentDifference
import Pythagorean.ComponentFatou
import Pythagorean.Gram

/-!
# Localizing bounded means and centring the generator tests
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set Successive
open scoped ProbabilityTheory Topology

variable {X ι : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ]

theorem bounded_int {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem bounded_average {f : X → ℝ} (hm : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (bounded_int hm hb).norm
    (integrable_const (1:ℝ)) ?_).trans_eq ?_)
  · exact fun x => (Real.norm_eq_abs _).le.trans (hb x)
  rw [integral_const,probReal_univ,one_smul]

theorem mean_measurable (w : Weights) {g : Param → X → ℝ} (hg : ∀ p, Measurable (g p)) :
    Measurable (fun x => w.mean fun p => g p x) := by
  unfold Weights.mean
  exact Finset.measurable_fun_sum _ fun p _ => measurable_const.mul (hg p)

variable [StandardBorelSpace X]

theorem localize (hu : U ≤ m) {F : Filter ι} [F.NeBot] (hF : Fatou F)
    {f : ι → X → ℝ} (hm : ∀ i, Measurable (f i))
    (hl : ∀ i x, 0 ≤ f i x) (hb : ∀ i x, f i x ≤ 1)
    (ht : Tendsto (fun i => ∫ x, f i x ∂μ) F (𝓝 0)) :
    ∀ᵐ x ∂μ, ∃ P : Ultrafilter ι, (P : Filter ι) ≤ F ∧
      Tendsto (fun i => ∫ y, f i y ∂conditional μ hu x) (P : Filter ι) (𝓝 0) := by
  have hb' (i x) : |f i x| ≤ 1 := (abs_of_nonneg (hl i x)).le.trans (hb i x)
  refine refine_zero hF (fun i => (mean_meas hu (hm i)).mono hu le_rfl)
    (fun i _ => integral_nonneg (hl i)) (C := 1)
    (fun i _ => (le_abs_self _).trans (bounded_average (hm i) (hb' i))) ?_
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  have hi : Integrable (f i) (conditional μ hu ∘ₘ μ) := by
    rw [stationary]
    exact bounded_int (hm i) (hb' i)
  have he := integral_mixture _ hi
  rwa [stationary] at he

theorem difference_centered (hu : U ≤ m) {A : Set X} (ha : MeasurableSet A) :
    Centered μ U (difference (conditional μ hu) A) := by
  intro E he
  have hi : Integrable (fun x => (conditional μ hu x).real A) μ :=
    integrable_condExp.congr (local_mass hu ha).symm
  unfold difference
  rw [integral_sub (ind_integrable ha).integrableOn hi.integrableOn,
    integral_congr_ae (ae_restrict_of_ae (local_mass hu ha)),
    setIntegral_condExp hu (ind_integrable ha) he,sub_self]

end Pythagorean.Components

