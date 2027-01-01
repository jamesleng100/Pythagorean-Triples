import Pythagorean.JointPullback
import Pythagorean.JointConditionalVector

/-!
# Equality of projection norms forces stability after pullback
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory Joint Filter
open scoped InnerProductSpace

variable {X Y Z : Type} {U : MeasurableSpace X} {V : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {π : Y → X} {σ : Z → Y}

theorem pull_comp (hp : MeasurePreserving π ν μ) (hq : MeasurePreserving σ ρ ν)
    (f : Lp ℝ 2 μ) : pull (hp.comp hq) f = pull hq (pull hp f) := by
  apply Lp.ext
  exact (pull_apply (hp.comp hq) f).trans
    ((pull_apply hq (pull hp f)).trans (hq.quasiMeasurePreserving.ae (pull_apply hp f))).symm

theorem pull_congr {τ : Y → X} (hp : MeasurePreserving π ν μ)
    (hq : MeasurePreserving τ ν μ) (he : π =ᵐ[ν] τ) (f : Lp ℝ 2 μ) :
    pull hp f = pull hq f := by
  apply Lp.ext
  filter_upwards [pull_apply hp f,pull_apply hq f,he] with y h₁ h₂ h₃
  rw [h₁,h₂,Function.comp_apply,Function.comp_apply,h₃]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pulled_projection (hu : U ≤ m) (hp : MeasurePreserving π ν μ)
    (hm : Measurable[V,U] π) (f : Lp ℝ 2 μ) :
    AEStronglyMeasurable[V] (⇑(pull hp (project hu f))) ν := by
  have he : ⇑(pull hp (project hu f)) =ᵐ[ν] (μ[⇑f | U]) ∘ π :=
    (pull_apply hp _).trans (hp.quasiMeasurePreserving.ae (project_apply hu f))
  exact (stronglyMeasurable_condExp.comp_measurable hm).aestronglyMeasurable.congr he.symm

theorem energy_formula (hu : U ≤ m) (hv : V ≤ n) (hp : MeasurePreserving π ν μ)
    (hm : Measurable[V,U] π) (f : Lp ℝ 2 μ) :
    ‖project hv (pull hp f) - pull hp (project hu f)‖^2 =
      ‖project hv (pull hp f)‖^2 - ‖project hu f‖^2 := by
  rw [norm_sub_sq_real,LinearIsometry.norm_map,
    project_inner hv _ _ (pulled_projection hu hp hm f),LinearIsometry.inner_map_map,
    ← project_inner hu f _ (project_measurable hu f),real_inner_self_eq_norm_sq]
  ring

theorem energy_mono (hu : U ≤ m) (hv : V ≤ n) (hp : MeasurePreserving π ν μ)
    (hm : Measurable[V,U] π) (f : Lp ℝ 2 μ) :
    ‖project hu f‖^2 ≤ ‖project hv (pull hp f)‖^2 :=
  sub_nonneg.mp ((sq_nonneg _).trans_eq (energy_formula hu hv hp hm f))

theorem pull_project_of_eq (hu : U ≤ m) (hv : V ≤ n) (hp : MeasurePreserving π ν μ)
    (hm : Measurable[V,U] π) {f : Lp ℝ 2 μ}
    (he : ‖project hv (pull hp f)‖^2 = ‖project hu f‖^2) :
    project hv (pull hp f) = pull hp (project hu f) := by
  have ht := energy_formula hu hv hp hm f
  rw [he,sub_self] at ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))

theorem energy_bound (hu : U ≤ m) (f : Lp ℝ 2 μ) : ‖project hu f‖^2 ≤ ‖f‖^2 := by
  have h := sq_nonneg ‖f - project hu f‖
  rw [norm_sub_sq_real,← project_inner hu f _ (project_measurable hu f),
    real_inner_self_eq_norm_sq] at h
  linarith

end Pythagorean.Sating

