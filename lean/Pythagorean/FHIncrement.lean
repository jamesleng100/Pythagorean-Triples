import Pythagorean.FHEnsemble

/-!
# An increment of the expected energy when the averaged error is large
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open MeasureTheory

namespace Ensemble
variable {Ω : Type*} [MeasurableSpace Ω] (F : Ensemble Ω)
variable {M N : ℕ} [Fact M.Prime] {P P' : Plan} (μ : Measure Ω) [IsProbabilityMeasure μ]

def score (M N : ℕ) [Fact M.Prime] (P : Plan) :=
  ∫ ω, power (smooth N (P.K M) (F.value ω)) ∂μ

def error (M N : ℕ) [Fact M.Prime] (P P' : Plan) :=
  avg (fun x => ∫ ω, ‖(smooth N (P'.K M) (F.value ω) - smooth N (P.K M) (F.value ω)) x‖ ∂μ)

theorem score_bounds (hm : P.Fits M) (hn : N ≤ M) :
    0 ≤ F.score μ M N P ∧ F.score μ M N P ≤ 1 := by
  constructor
  · exact integral_nonneg fun ω => avg_nonneg fun x => sq_nonneg _
  have he (ω : Ω) : power (smooth N (P.K M) (F.value ω)) ≤ 1 :=
    avg_le fun x => pow_le_one₀ (norm_nonneg _) ((P.structured hm hn (F.law ω)).1 x)
  simpa [score] using integral_mono (F.power_integrable μ hm hn) (integrable_const (1:ℝ)) he

theorem increment (h : P.Refines P') (hm : P'.Fits M) (hn : N ≤ M)
    {ε : ℝ} (he : 0 < ε) (hl : ε < F.error μ M N P P') :
    F.score μ M N P + ε^2 < F.score μ M N P' := by
  have hi := F.error_integrable μ (h.fits hm) hm hn
  have hp := F.power_integrable μ (h.fits hm) hn
  have hp' := F.power_integrable μ hm hn
  have ht := integral_mono ((hi.const_mul (2*ε)).add hp)
    ((integrable_const (ε^2)).add hp') (fun ω => h.error_control hm hn (F.value ω) ε)
  simp only [Pi.add_apply] at ht
  rw [integral_add (hi.const_mul _) hp,integral_add (integrable_const _) hp',
    integral_const_mul,F.error_swap μ (h.fits hm) hm hn,integral_const,
    probReal_univ,one_smul] at ht
  unfold score
  unfold error at hl
  linarith only [ht,mul_lt_mul_of_pos_left hl he]

end Ensemble

end Pythagorean.Cube.FH
