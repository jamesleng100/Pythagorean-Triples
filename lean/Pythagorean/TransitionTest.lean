import Pythagorean.CrossL2

/-!
# Conditional expectations on finite pieces of an infinite coupling
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate ENNReal

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure Ω} {μ : Measure X} {ν : Measure Y}
  {a : Ω → X} {b : Ω → Y}


theorem lift_local {S : Set Ω} (hs : σ S ≠ ∞) (h : MeasurePreserving b σ ν) (f : Space ν) :
    IntegrableOn (⇑f ∘ b) S σ := by
  letI : IsFiniteMeasure (σ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hs⟩
  have hi : MemLp (⇑(lift h f)) 2 (σ.restrict S) := (Lp.memLp _).mono_measure Measure.restrict_le_self
  exact (hi.integrable fact_one_le_two_ennreal.elim).congr (ae_restrict_of_ae (lift_apply h f))

theorem markov_mass (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    {S : Set X} (hs : MeasurableSet S) (hfin : μ S ≠ ∞) (f : Space ν) :
    (∫ w in a ⁻¹' S, markov ha hb f (a w) ∂σ) = ∫ w in a ⁻¹' S, f (b w) ∂σ := by
  have hf : σ (a ⁻¹' S) ≠ ∞ := by rwa [ha.measure_preimage hs.nullMeasurableSet]
  let u : Space μ := indicatorConstLp 2 hs hfin (1:ℂ)
  let v : Space σ := indicatorConstLp 2 (ha.measurable hs) hf (1:ℂ)
  have he : lift ha u = v := by
    have hu : ⇑u =ᵐ[μ] S.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    have hv : ⇑v =ᵐ[σ] (a ⁻¹' S).indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
    apply Lp.ext
    filter_upwards [lift_apply ha u,ha.quasiMeasurePreserving.ae hu,hv] with w h₁ h₂ h₃
    rw [h₁,h₃,Function.comp_apply,h₂]
    by_cases hw : a w ∈ S <;> simp [hw]
  have hr := markov_inner ha hb u f
  rw [he] at hr
  calc
    _ = ∫ x in S, markov ha hb f x ∂μ := by
      have h : Measurable (⇑(markov ha hb f)) := (Lp.stronglyMeasurable _).measurable
      rw [← setIntegral_map hs h.aestronglyMeasurable ha.measurable.aemeasurable,ha.map_eq]
    _ = ⟪u,markov ha hb f⟫_ℂ := (L2.inner_indicatorConstLp_one hs hfin _).symm
    _ = ⟪v,lift hb f⟫_ℂ := hr
    _ = ∫ w in a ⁻¹' S, lift hb f w ∂σ := L2.inner_indicatorConstLp_one (ha.measurable hs) hf _
    _ = _ := integral_congr_ae (ae_restrict_of_ae (lift_apply hb f))

theorem markov_deviation (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (f : Space ν) :
    ‖lift ha (markov ha hb f) - lift hb f‖ ^ 2 = ‖f‖ ^ 2 - ‖markov ha hb f‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ),lift_norm,lift_norm,← markov_inner,inner_self_eq_norm_sq]
  ring

theorem markov_bound (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (f : Space ν) : ‖markov ha hb f‖ ≤ ‖f‖ := by
  nlinarith [norm_nonneg f,norm_nonneg (markov ha hb f),markov_deviation ha hb f,
    sq_nonneg ‖lift ha (markov ha hb f) - lift hb f‖]

theorem markov_exact (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    {f : Space ν} (h : ‖markov ha hb f‖ = ‖f‖) :
    ∀ᵐ w ∂σ, markov ha hb f (a w) = f (b w) := by
  have he := markov_deviation ha hb f
  rw [h,sub_self,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at he
  exact ((lift_apply ha _).symm.trans (EventuallyEq.of_eq (congrArg (fun g : Space σ => ⇑g) he))).trans
    (lift_apply hb f)

end Pythagorean.Cross

