import Mathlib

/-!
# Conditional probability tests for eliminating a common factor
-/

noncomputable section

namespace Pythagorean.Removal

open Set Filter MeasureTheory

variable {Ω : Type} {W : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {E C V : Set Ω} {r : ℝ}

def event (C : Set Ω) := C.indicator (fun _ => (1 : ℝ))

def chance (μ : Measure Ω) (W : MeasurableSpace Ω) (C : Set Ω) :=
  μ[event C | W]

theorem event_integrable (hc : MeasurableSet C) : Integrable (event C) μ :=
  (integrable_const _).indicator hc

theorem chance_measurable (μ : Measure Ω) (W : MeasurableSpace Ω) (C : Set Ω) :
    Measurable[W, borel ℝ] (chance (m := m) μ W C) := stronglyMeasurable_condExp.measurable

theorem chance_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    (hw : W ≤ m) (hc : MeasurableSet C) (hv : MeasurableSet[W] V) :
    (∫ x in V, chance μ W C x ∂μ) = μ.real (C ∩ V) := by
  unfold chance
  rw [setIntegral_condExp hw (event_integrable hc) hv,event,setIntegral_indicator hc,
    setIntegral_const,smul_eq_mul,mul_one,inter_comm]

def good (μ : Measure Ω) (W : MeasurableSpace Ω) (r : ℝ) (C E : Set Ω) :=
  {x | r * chance (m := m) μ W (C \ E) x < chance (m := m) μ W C x}

theorem good_measurable (μ : Measure Ω) (W : MeasurableSpace Ω) (r : ℝ) (C E : Set Ω) :
    MeasurableSet[W] (good (m := m) μ W r C E) :=
  measurableSet_lt (measurable_const.mul (chance_measurable (m := m) μ W _))
    (chance_measurable (m := m) μ W _)

omit [IsFiniteMeasure μ] in
theorem strict_integral {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hv : MeasurableSet V) (hp : 0 < μ.real V) (h : ∀ x ∈ V, f x < g x) :
    (∫ x in V, f x ∂μ) < ∫ x in V, g x ∂μ := by
  have hh : 0 ≤ᵐ[μ.restrict V] g - f :=
    (ae_restrict_mem (μ := μ) hv).mono fun x hx => sub_nonneg.mpr (h x hx).le
  rw [← sub_pos,← integral_sub' hg.integrableOn hf.integrableOn,
    integral_pos_iff_support_of_nonneg_ae hh (hg.sub hf).integrableOn]
  have hv' : 0 < μ V := pos_of_ne_zero fun hz => hp.ne' (by simp [Measure.real,hz])
  have hs : V ⊆ Function.support (g - f) :=
    fun x hx => (sub_pos.mpr (h x hx)).ne'
  exact lt_of_lt_of_le hv' (by
    have ht := measure_mono (μ := μ.restrict V) hs
    rwa [Measure.restrict_apply hv,inter_self] at ht)

omit [IsFiniteMeasure μ] in
theorem good_strict (hv : MeasurableSet V) (hp : 0 < μ.real V)
    (h : V ⊆ good μ W r C E)
    (h₁ : (∫ x in V, chance μ W C x ∂μ) = μ.real (C ∩ V))
    (h₂ : (∫ x in V, chance μ W (C \ E) x ∂μ) = μ.real ((C \ E) ∩ V)) :
    r * μ.real ((C \ E) ∩ V) < μ.real (C ∩ V) := by
  rw [← h₁,← h₂,← integral_const_mul]
  exact strict_integral (integrable_condExp.const_mul _) integrable_condExp hv hp fun _ hx => h hx

theorem bad_bound (hw : W ≤ m) (hc : MeasurableSet C) (he : MeasurableSet E)
    (hv : MeasurableSet[W] V) (h : V ⊆ (good μ W r C E)ᶜ) :
    μ.real (C ∩ V) ≤ r * μ.real ((C \ E) ∩ V) := by
  rw [← chance_integral μ hw hc hv,← chance_integral μ hw (hc.diff he) hv,← integral_const_mul]
  refine integral_mono_ae integrable_condExp.integrableOn
    (integrable_condExp.const_mul _).integrableOn ?_
  exact (ae_restrict_mem (hw V hv)).mono fun x hx => le_of_not_gt (h hx)

end Pythagorean.Removal

