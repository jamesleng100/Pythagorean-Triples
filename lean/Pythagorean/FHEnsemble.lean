import Pythagorean.FHEnergy

/-!
# Measurability and integrability for families of multiplicative functions
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

/-- Measurability is required only at positive integer coordinates. -/
structure Ensemble (Ω : Type*) [MeasurableSpace Ω] where
  value : Ω → ℕ → ℂ
  law : ∀ ω, Multiplicative (value ω)
  coord : ∀ n, 0 < n → Measurable (fun ω => value ω n)

namespace Ensemble
variable {Ω : Type*} [MeasurableSpace Ω] (F : Ensemble Ω)
variable {M N : ℕ} [Fact M.Prime] {P P' : Plan} (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem meas (P : Plan) (N : ℕ) (x : ZMod M) :
    Measurable (fun ω => smooth N (P.K M) (F.value ω) x) := by
  unfold smooth
  exact (Finset.measurable_fun_sum _ (fun n hn =>
    (F.coord n (mem_Icc.mp hn).1).mul measurable_const)).div_const _

theorem power_integrable (hm : P.Fits M) (hn : N ≤ M) :
    Integrable (fun ω => power (smooth N (P.K M) (F.value ω))) μ := by
  have he : Measurable (fun ω => power (smooth N (P.K M) (F.value ω))) := by
    unfold power avg
    exact (Finset.measurable_fun_sum _ (fun x _ => (F.meas P N x).norm.pow_const 2)).div_const _
  refine (integrable_const (1:ℝ)).mono' he.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ power _ from avg_nonneg fun _ => sq_nonneg _)]
  exact avg_le fun x => pow_le_one₀ (norm_nonneg _) ((P.structured hm hn (F.law ω)).1 x)

theorem point_integrable (hm : P.Fits M) (hm' : P'.Fits M) (hn : N ≤ M) (x : ZMod M) :
    Integrable (fun ω => ‖(smooth N (P'.K M) (F.value ω) -
      smooth N (P.K M) (F.value ω)) x‖) μ := by
  refine (integrable_const (2:ℝ)).mono'
    ((F.meas P' N x).sub (F.meas P N x)).norm.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [norm_norm]
  exact (norm_sub_le _ _).trans ((add_le_add ((P'.structured hm' hn (F.law ω)).1 x)
    ((P.structured hm hn (F.law ω)).1 x)).trans_eq (by norm_num))

theorem error_integrable (hm : P.Fits M) (hm' : P'.Fits M) (hn : N ≤ M) :
    Integrable (fun ω => l1 (smooth N (P'.K M) (F.value ω) -
      smooth N (P.K M) (F.value ω))) μ := by
  unfold l1 avg
  exact (integrable_finsetSum _ (fun x _ => F.point_integrable μ hm hm' hn x)).div_const _

theorem error_swap (hm : P.Fits M) (hm' : P'.Fits M) (hn : N ≤ M) :
    (∫ ω, l1 (smooth N (P'.K M) (F.value ω) - smooth N (P.K M) (F.value ω)) ∂μ) =
    avg (fun x => ∫ ω, ‖(smooth N (P'.K M) (F.value ω) -
      smooth N (P.K M) (F.value ω)) x‖ ∂μ) := by
  unfold l1 avg
  rw [integral_div,integral_finsetSum _ (fun x _ => F.point_integrable μ hm hm' hn x)]

end Ensemble

end Pythagorean.Cube.FH
