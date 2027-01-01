import Pythagorean.SquareThreshold
import Pythagorean.LawSelector

/-!
# Conditional L² bounds for events in the enlarged system
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set Filter Joint RelativeSquare
open scoped Topology

variable {ι X Y : Type} {U : MeasurableSpace X} {W : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {π : Y → X}

theorem PreservesLaw.test_bound (h : PreservesLaw ν μ π W U)
    (hp : MeasurePreserving π ν μ) (hu : U ≤ m) {A : Set Y} (ha : MeasurableSet[W] A)
    (f : Lp ℝ 2 μ) : (∫ y in A, f (π y) ∂ν) ≤ ‖project hu f‖ := by
  have hf := (Lp.memLp f).integrable fact_one_le_two_ennreal.elim
  let g := μ[⇑f | U]
  have hg : Integrable g μ := integrable_condExp
  have hc : Centered μ U (⇑f - g) := by
    intro B hb
    rw [integral_sub' hf.integrableOn hg.integrableOn]
    exact sub_eq_zero.mpr (setIntegral_condExp hu hf hb).symm
  have hx := h _ (hf.sub hg) hc A ha
  have hi := hp.integrable_comp_of_integrable hg
  change (∫ y in A, ((⇑f ∘ π) - (g ∘ π)) y ∂ν) = 0 at hx
  rw [integral_sub' (hp.integrable_comp_of_integrable hf).integrableOn hi.integrableOn] at hx
  have he : ⇑(pull hp (project hu f)) =ᵐ[ν] g ∘ π :=
    (pull_apply hp _).trans (hp.quasiMeasurePreserving.ae (project_apply hu f))
  calc
    _ = ∫ y in A, (g ∘ π) y ∂ν := sub_eq_zero.mp hx
    _ ≤ ∫ y in A, |(g ∘ π) y| ∂ν :=
      integral_mono hi.integrableOn hi.abs.integrableOn (fun _ => le_abs_self _)
    _ ≤ ∫ y, |(g ∘ π) y| ∂ν :=
      setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
    _ = ∫ y, |pull hp (project hu f) y| ∂ν :=
      integral_congr_ae (he.symm.mono fun _ hh => congrArg abs hh)
    _ ≤ _ := (integral_le_norm _).trans_eq (LinearIsometry.norm_map _ _)

namespace Family

theorem doubleMean_norm_zero {u : ι → Weights} {F : Filter ι} {f : Param → Param → ℝ}
    (h : Tendsto (fun i => doubleMean (u i) (fun p q => (f p q)^2)) F (𝓝 0)) :
    Tendsto (fun i => doubleMean (u i) f) F (𝓝 0) := by
  apply Spectrum.tendsto_sq_norm_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => sq_nonneg _) fun i => ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact ((u i).square_mean_le _).trans ((u i).mean_mono fun p => (u i).square_mean_le (f p))

end Family

end Pythagorean.Relative

