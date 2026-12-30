import Pythagorean.Reference

/-!
# Continuous approximation on a compact factor

Approximate each projected colour test on the common compact space of base
codes and phases. The factorization step uses the measurable factorization
lemma, and the error estimate is for the sum over the whole palette.
-/

noncomputable section

namespace Pythagorean.Reference

open MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction

variable {V K : Type*} {Z : MeasurableSpace V} [m : MeasurableSpace V]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [b : MeasurableSpace K]
  [BorelSpace K] {ν : Measure V} [IsFiniteMeasure ν] {k : V → K}
  {η : ℝ} {r : ℕ}

theorem continuous_approximation (hk : Measurable k) {f : V → ℝ}
    (hf : Measurable[b.comap k] f) (hi : Integrable f ν) (he : 0 < η) :
    ∃ q : K →ᵇ ℝ, Integrable (fun v => |f v - q (k v)|) ν ∧
      (∫ v, |f v - q (k v)| ∂ν) ≤ η := by
  obtain ⟨g,hg,rfl⟩ := hf.exists_eq_measurable_comp
  have h' : Integrable g (ν.map k) :=
    (integrable_map_measure hg.aestronglyMeasurable hk.aemeasurable).mpr hi
  obtain ⟨q,hq,hq'⟩ := h'.exists_boundedContinuous_integral_sub_le he
  have hm : Measurable (fun x => ‖g x - q x‖) := (hg.sub q.continuous.measurable).norm
  rw [integral_map hk.aemeasurable hm.aestronglyMeasurable] at hq
  exact ⟨q, (hi.sub (hq'.comp_aemeasurable hk.aemeasurable)).abs,
    by simpa only [Function.comp_apply, Real.norm_eq_abs] using hq⟩

theorem simultaneous_approximation (hk : Measurable k) {p : Fin r → V → ℝ}
    (hm : ∀ a, Measurable[b.comap k] (p a)) (hi : ∀ a, Integrable (p a) ν) (he : 0 < η) :
    ∃ Q : K → Fin r → ℝ, Continuous Q ∧
      (∀ i, Integrable (fun v => |p i v - Q (k v) i|) ν) ∧
      (∫ v, discrepancy p (fun i v => Q (k v) i) v ∂ν) < η := by
  let e := η / (r+1 : ℝ)
  have he' : 0 < e := by unfold e; positivity
  choose q hq hq' using fun i => continuous_approximation hk (hm i) (hi i) he'
  refine ⟨fun x i => q i x, continuous_pi (fun i => (q i).continuous), hq, ?_⟩
  unfold discrepancy
  rw [integral_finsetSum _ (fun i _ => hq i)]
  refine (Finset.sum_le_sum (fun i _ => hq' i)).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul : (r+1 : ℝ) * e = η := mul_div_cancel₀ _ (by positivity)
  linarith


end Pythagorean.Reference
