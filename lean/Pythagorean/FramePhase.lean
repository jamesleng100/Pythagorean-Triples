import Pythagorean.CodeMatch
import Pythagorean.CrossSample
import Pythagorean.LinePhase

/-!
# Reading a constant fibre phase and recognizing zero lines
-/

noncomputable section

namespace Pythagorean.Frames

open MeasureTheory ProbabilityTheory Filter Components Cross Lines Joint

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {U : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ] (hu : U ≤ m)
  {f : X → Circle}

theorem mean_phase_meas (hf : Measurable f) :
    Measurable[U,inferInstance] (fun x => phaseMean (conditional μ hu x) f) := by
  have hm : Measurable (fun x => (f x:ℂ)) :=
    (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).measurable.comp hf
  simp only [phaseMean,value]
  exact hm.stronglyMeasurable.integral_condExpKernel.measurable

theorem base_phase (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, Flat (conditional μ hu x) f) :
    ∃ w : X → Circle, Measurable[U,inferInstance] w ∧ f =ᵐ[μ] w := by
  let w (x : X) := Circle.exp (phaseMean (conditional μ hu x) f).arg
  have hw : Measurable[U,inferInstance] w :=
    Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp (mean_phase_meas hu hf))
  refine ⟨w,hw,?_⟩
  have he : ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, f y = w y := by
    filter_upwards [known (μ := μ) hu hw,h] with x hx ht
    filter_upwards [hx,(Codes.flat_iff _ _).mp ht] with y hy hz
    rw [hy]
    unfold w
    rw [← hz,Circle.exp_arg]
  have hh := Measure.ae_comp_of_ae_ae (κ := conditional μ hu)
    (measurableSet_eq_fun hf (hw.mono hu le_rfl)) he
  rwa [stationary] at hh

theorem zero_line (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, phaseMean (conditional μ hu x) f = 0) :
    ZeroLine μ U f := by
  intro c S hS
  have hi : Integrable (coord c f) μ := (parts hf c).integrable
  have ht : μ[coord c f | U] =ᵐ[μ] (fun _ => (0:ℝ)) := by
    refine (local_mean hu hi).symm.trans ?_
    filter_upwards [h] with x hx
    have hv := (circ_mem (conditional μ hu x) hf).integrable fact_one_le_two_ennreal.elim
    cases c
    · exact (integral_re hv).trans (congrArg Complex.re hx)
    exact (integral_im hv).trans (congrArg Complex.im hx)
  rw [← setIntegral_condExp hu hi hS,integral_congr_ae (ae_restrict_of_ae ht),integral_zero]

end Pythagorean.Frames

