import Pythagorean.JoiningAction
import Pythagorean.Gram

/-!
# Continuous tests of the threefold law
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology BoundedContinuousFunction

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Action μ} {u : ι → Weights} {P : Ultrafilter ι} {J : Joining μ}

def translateFirst (S : Action μ) (q : D) : Three X → Three X :=
  Prod.map (S.T q) id

omit [IsProbabilityMeasure μ] in
theorem Joining.translate_first (h : J.law = μ.prod J.opposite) (S : Action μ) (q : D) :
    MeasurePreserving (translateFirst S q) J.law J.law := by
  have hm : Measurable (translateFirst S q) :=
    ((S.preserves q).measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨hm,Measure.ext_prod ?_⟩
  intro A B ha hb
  rw [Measure.map_apply hm (ha.prod hb)]
  change J.law ((S.T q ⁻¹' A) ×ˢ B) = J.law (A ×ˢ B)
  rw [h,Measure.prod_prod,Measure.prod_prod,(S.preserves q).measure_preimage ha.nullMeasurableSet]

variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

theorem Weights.integral_sample (w : Weights) (S : Action μ)
    {g : Three X → ℝ} (hg : Continuous g) {f : Param → ℝ}
    (hf : ∀ p x, g (S.sample p x) = f p) :
    (∫ t, g t ∂w.law S) = w.mean f := by
  let G : Three X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩
  have hi (p) : Integrable g (μ.map (S.sample p)) := by
    have : IsProbabilityMeasure (μ.map (S.sample p)) :=
      Measure.isProbabilityMeasure_map (S.sample_measurable p).aemeasurable
    exact BoundedContinuousFunction.integrable _ G
  have hh := w.setIntegral S MeasurableSet.univ hi
  simpa only [setIntegral_univ,preimage_univ,Measure.restrict_univ,hf,integral_const,probReal_univ,one_smul] using hh

theorem Joining.integral_limit
    (h : Tendsto (fun i => ((u i).joining S).probLaw) P (𝓝 J.probLaw))
    {g : Three X → ℝ} (hg : Continuous g) {f : Param → ℝ}
    (hf : ∀ p x, g (S.sample p x) = f p) :
    Tendsto (fun i => (u i).mean f) P (𝓝 (∫ t, g t ∂J.law)) := by
  let G : Three X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩
  have ht := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).tendsto
    J.probLaw).comp h
  apply ht.congr'
  exact Eventually.of_forall fun i => (u i).integral_sample S hg hf

theorem Joining.translate_limit
    (h : Tendsto (fun i => ((u i).joining S).probLaw) P (𝓝 J.probLaw))
    (hp : J.law = μ.prod J.opposite) (q : D) (hc : Continuous (S.T q))
    {g : Three X → ℝ} (hg : Continuous g) {f f' : Param → ℝ}
    (hf : ∀ p x, g (S.sample p x) = f p)
    (hf' : ∀ p x, g (translateFirst S q (S.sample p x)) = f' p) :
    Tendsto (fun i => (u i).mean fun p => f p - f' p) P (𝓝 0) := by
  have hτ : Continuous (translateFirst S q) := (hc.comp continuous_fst).prodMk continuous_snd
  have e : (∫ x, g (translateFirst S q x) ∂J.law) = ∫ x, g x ∂J.law := by
    rw [← integral_map hτ.measurable.aemeasurable hg.aestronglyMeasurable,
      (translate_first hp S q).map_eq]
  have h₁ := integral_limit h hg hf
  have h₂ := integral_limit h (hg.comp hτ) (f := f') hf'
  simp only [Function.comp_apply,e] at h₂
  have ht := h₁.sub h₂
  rw [sub_self] at ht
  exact ht.congr' (Eventually.of_forall fun i => ((u i).mean_sub f f').symm)

end Pythagorean
