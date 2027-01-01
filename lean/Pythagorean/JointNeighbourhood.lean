import Pythagorean.JointStrong
import Pythagorean.Koopman
import Pythagorean.HaarOrder

/-!
# Smearing a continuous rotation test in a neighbourhood of the identity
-/

noncomputable section

namespace Pythagorean.Joint

open Filter MeasureTheory Spectrum Metric
open scoped Topology InnerProductSpace

variable {H : Type} [CommGroup H] [MetricSpace H] [CompactSpace H]
  [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

abbrev uniform := Ordering.uniform H

def rotation (ρ : D →* H) : Action (uniform (H := H)) where
  T q x := ρ q * x
  one x := by rw [map_one,one_mul]
  mul q r x := by rw [map_mul,mul_assoc]
  preserves q := Ordering.left_preserves H (ρ q)

theorem ball_positive {δ : ℝ} (hδ : 0 < δ) :
    0 < (uniform (H := H)).real (ball 1 δ) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  unfold uniform Ordering.uniform
  exact (measure_ball_pos _ _ hδ).ne'

theorem local_average_error (f : C(H,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : H,
      |uniform.real (ball (1:H) δ) * f t - ∫ x in ball (1:H) δ, f (t*x) ∂uniform| ≤
        ε * uniform.real (ball (1:H) δ) := by
  have hu := CompactSpace.uniformContinuous_of_continuous
    (f.continuous.comp (continuous_fst.mul continuous_snd : Continuous fun z : H × H => z.1*z.2))
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp hu ε he
  refine ⟨δ,hδ,fun t => ?_⟩
  have hi : Integrable (fun x => f (t*x)) uniform :=
    (f.continuous.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← smul_eq_mul,← setIntegral_const,← integral_sub (integrable_const _) hi.integrableOn,
    ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) ?_
  filter_upwards [ae_restrict_mem (μ := uniform) measurableSet_ball] with x hx
  have hl : dist (t,1) (t,x) < δ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm]
    exact hx
  have ht : dist (f (t*1)) (f (t*x)) < ε := hh hl
  rw [mul_one,dist_eq_norm] at ht
  exact ht.le

theorem event_pairing {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (T : Action μ) {g : X → ℝ} (hg : MemLp g 2 μ) {B : Set X} (hB : MeasurableSet B) (q : D) :
    ⟪T.koopman.T q (hg.toLp g),event μ hB⟫_ℝ = ∫ x in B, g (T.T q x) ∂μ := by
  rw [real_inner_comm,event_integral]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  exact (T.koopman_apply q _).trans ((T.preserves q).quasiMeasurePreserving.ae hg.coeFn_toLp)

set_option maxHeartbeats 1200000 in
theorem rotation_inner (ρ : D →* H) (f : C(H,ℝ)) :
    ∃ v : Lp ℝ 2 (uniform (H := H)), ∀ {B : Set H} (hB : MeasurableSet B) (q : D),
      ⟪(rotation ρ).koopman.T q v,event uniform hB⟫_ℝ = ∫ x in B, f (ρ q * x) ∂uniform := by
  have hf : MemLp (⇑f) 2 uniform := MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall f.norm_coe_le_norm)
  exact ⟨hf.toLp f,fun hB q => event_pairing (rotation ρ) hf hB q⟩

end Pythagorean.Joint

