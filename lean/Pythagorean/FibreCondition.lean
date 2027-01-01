import Pythagorean.FibreFields

/-!
# Successive conditioning on an arbitrary field and a countable one

Over almost every fibre of U, conditioning on V agrees with the
global conditional law given U and V together. The countability
requirement applies only to the extra information V.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set
open scoped ProbabilityTheory

variable {X : Type} {U V : MeasurableSpace X} [m : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem identify {K : Kernel X X} [IsMarkovKernel K] (hv : V ≤ m)
    (hs : K ∘ₘ μ = μ) (hle : V ≤ fixed μ K)
    (hm : ∀ A ∈ samples X, Measurable[fixed μ (conditional μ hv),inferInstance]
      (fun y => (K y).real A)) :
    ∀ᵐ y ∂μ, conditional μ hv y = K y := by
  apply ae_ext
  intro A ha
  let g (y) := (K y).real A
  have hg := hm A ha
  have hA := sample_meas ha
  have hi : Integrable g μ :=
    (integrable_const (1:ℝ)).mono' (hg.mono fixed_le le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
        exact (mass_range K A x).2)
  have he : g =ᵐ[μ] μ[g | V] := by
    refine EventuallyEq.trans ?_ (local_mean hv hi)
    filter_upwards [fixed_function hg] with y hy
    refine Eq.trans ?_ (integral_congr_ae (EventuallyEq.symm (show g =ᵐ[conditional μ hv y] fun _ => g y from hy)))
    rw [integral_const,probReal_univ,one_smul]
  refine (local_mass hv hA).trans (EventuallyEq.symm ?_)
  refine ae_eq_condExp_of_forall_setIntegral_eq hv (ind_integrable hA)
    (fun _ _ _ => hi.integrableOn) ?_
    (stronglyMeasurable_condExp.aestronglyMeasurable.congr he.symm)
  intro B hb _
  rw [integral_fixed hs (hle _ hb) (ind_integrable hA)]
  exact integral_congr_ae (Eventually.of_forall fun _ => (ind_integral hA).symm)

theorem two_steps (μ : Measure X) [IsProbabilityMeasure μ] (hu : U ≤ m) (hv : V ≤ m)
    [@CountablyGenerated X V] :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x,
      conditional (conditional μ hu x) hv y = conditional μ (sup_le hu hv) y := by
  let K := conditional μ (sup_le hu hv)
  have hl : V ≤ almost μ (fun x => fixed (conditional μ hu x) K) := by
    intro A ha
    have he := le_fixed μ (sup_le hu hv) A ((show V ≤ U ⊔ V from le_sup_right) A ha)
    exact (passes hu he.2).mono fun _ hh => ⟨hv _ ha,hh⟩
  letI : Countable (samples X) := (samples_countable X).to_subtype
  have hh (A : samples X) := almost_measurable μ hu hv
    (mass_meas (μ := μ) (sup_le hu hv) (sample_meas A.2))
  filter_upwards [le_almost hl,tower (μ := μ) hu (sup_le hu hv) le_sup_left,
    ae_all_iff.mpr hh] with x hle hs hm
  exact identify hv hs hle fun A ha => hm ⟨A,ha⟩

end Pythagorean.Components

