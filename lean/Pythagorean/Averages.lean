import Pythagorean.Weights
import Pythagorean.Slot

/-!
# The weighted integral of a test on one coordinate

The identities allow measurable event restrictions in all three positions
and an arbitrary integrable test in either of the last two.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter
open scoped ENNReal Topology

variable {V ι : Type*} [MeasurableSpace V] {ν : Measure V} {S : Action ν}

namespace Weights

def mean (w : Weights) (f : Param → ℝ) : ℝ := ∑ p ∈ w.shapes, (w.mass p).toReal * f p

theorem mass_finite (w : Weights) {p : Param} (hp : p ∈ w.shapes) : w.mass p ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((Finset.single_le_sum (f := w.mass) (fun _ _ => bot_le) hp).trans_eq w.total)

theorem setIntegral (w : Weights) (S : Action ν) {E : Set (Three V)}
    (hE : MeasurableSet E) {f : Three V → ℝ}
    (hf : ∀ p : Param, Integrable f (ν.map (S.sample p))) :
    (∫ t in E, f t ∂w.law S) =
      w.mean fun p => ∫ v in S.sample p ⁻¹' E, f (S.sample p v) ∂ν := by
  rw [← integral_indicator hE]
  unfold law mean
  rw [integral_finsetSum_measure (fun p hp =>
    ((hf p).indicator hE).smul_measure (w.mass_finite hp))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, smul_eq_mul, integral_indicator hE,
    setIntegral_map hE (hf p).aestronglyMeasurable (S.sample_measurable p).aemeasurable]

theorem mean_nonneg (w : Weights) {f : Param → ℝ} (hf : ∀ p, 0 ≤ f p) : 0 ≤ w.mean f :=
  Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (hf p)

theorem mean_mono (w : Weights) {f g : Param → ℝ} (h : ∀ p, f p ≤ g p) :
    w.mean f ≤ w.mean g :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) ENNReal.toReal_nonneg

theorem abs_mean (w : Weights) (f : Param → ℝ) : |w.mean f| ≤ w.mean (fun p => |f p|) := by
  unfold mean
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun p _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

end Weights

theorem Action.sample_marginal (S : Action ν) (p : Param) {a : Three V → V}
    (ha : Measurable a) (h : MeasurePreserving (a ∘ S.sample p) ν ν) :
    MeasurePreserving a (ν.map (S.sample p)) ν :=
  ⟨ha, (Measure.map_map ha (S.sample_measurable p)).trans h.map_eq⟩

namespace WeightedLimit

variable [IsProbabilityMeasure ν] {u : ι → Weights} {F : Filter ι} {J : Joining ν}

theorem boxes (h : WeightedLimit S u F J) : Joining.Boxes (fun i => (u i).joining S) F J := h

theorem mid (h : WeightedLimit S u F J) {A B C : Set V}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    {f : V → ℝ} (hf : Integrable f ν) :
    Tendsto (fun i => (u i).mean fun p =>
      ∫ v in S.sample p ⁻¹' (A ×ˢ (B ×ˢ C)), f (S.T (posNat p.second) v) ∂ν)
      F (𝓝 (∫ t in A ×ˢ (B ×ˢ C), f (Pythagorean.mid t) ∂J.law)) := by
  have hf' (p : Param) : Integrable (fun t => f (Pythagorean.mid t)) (ν.map (S.sample p)) :=
    (S.sample_marginal p (a := Pythagorean.mid) (measurable_fst.comp measurable_snd)
      (S.preserves (posNat p.second))).integrable_comp_of_integrable hf
  have ht := h.boxes.mid_integral ha hb hc hf
  exact ht.congr' (Eventually.of_forall fun i =>
    (u i).setIntegral S (ha.prod (hb.prod hc)) hf')

theorem last (h : WeightedLimit S u F J) {A B C : Set V}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    {f : V → ℝ} (hf : Integrable f ν) :
    Tendsto (fun i => (u i).mean fun p =>
      ∫ v in S.sample p ⁻¹' (A ×ˢ (B ×ˢ C)), f (S.T (posNat p.third) v) ∂ν)
      F (𝓝 (∫ t in A ×ˢ (B ×ˢ C), f (right t) ∂J.law)) := by
  have hf' (p : Param) : Integrable (fun t => f (right t)) (ν.map (S.sample p)) :=
    (S.sample_marginal p (a := right) (measurable_snd.comp measurable_snd)
      (S.preserves (posNat p.third))).integrable_comp_of_integrable hf
  have ht := h.boxes.right_integral ha hb hc hf
  exact ht.congr' (Eventually.of_forall fun i =>
    (u i).setIntegral S (ha.prod (hb.prod hc)) hf')

end WeightedLimit

end Pythagorean

