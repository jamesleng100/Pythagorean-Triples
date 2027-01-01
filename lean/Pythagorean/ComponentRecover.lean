import Pythagorean.ComponentDifference

/-!
# Recovery of the original conditional kernel on a component
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory

variable {X : Type} {V U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K : Kernel X X} [IsMarkovKernel K]

theorem recover (hs : K ∘ₘ μ = μ) (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, K y = K x) :
    ∀ᵐ x ∂μ, conditional μ (fixed_le (K := K) (μ := μ)) x = K x := by
  apply ae_ext
  intro A ha
  have hm := sample_meas ha
  let g (x) := (K x).real A
  have hg : Measurable[fixed μ K,inferInstance] g := by
    intro B hb
    refine ⟨(K.measurable_coe hm).ennreal_toReal hb,?_⟩
    filter_upwards [he] with x hx
    filter_upwards [hx] with y hy
    simp only [mem_preimage,g,hy]
  have hi : Integrable g μ :=
    (integrable_const (1:ℝ)).mono' (hg.mono fixed_le le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact (mass_range K A x).2)
  refine (local_mass fixed_le hm).trans (EventuallyEq.symm ?_)
  refine ae_eq_condExp_of_forall_setIntegral_eq fixed_le (ind_integrable hm)
    (fun _ _ _ => hi.integrableOn) ?_ hg.stronglyMeasurable.aestronglyMeasurable
  intro B hb _
  rw [integral_fixed hs hb (ind_integrable hm)]
  exact integral_congr_ae (Eventually.of_forall fun _ => (ind_integral hm).symm)

theorem same_fibres (hv : V ≤ m) (hu : U ≤ m) (hle : V ≤ U) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hv x,
      conditional (conditional μ hv x) (fixed_le (μ := conditional μ hv x) (K := conditional μ hu)) y =
        conditional μ hu y := by
  filter_upwards [tower (μ := μ) hv hu hle,passes hv (same_kernel (μ := μ) hu)] with x hx hh
  exact recover hx hh

end Pythagorean.Components

