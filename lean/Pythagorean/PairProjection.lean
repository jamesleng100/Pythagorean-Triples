import Pythagorean.FixedProjection
import Pythagorean.ArithRelation
import Pythagorean.Universal

/-!
# A scalar hypothesis on the second ratio implies the universal pair limit
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

variable {X ι : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u : ι → Weights} {F : Filter ι} {B : Set X}

theorem pair_coefficient (S : Action μ) (p : Param) (hb : MeasurableSet B) :
    μ.real (S.sample p ⁻¹' block univ B) =
      ⟪S.koopman.T (legTwo p) (event μ hb),event μ hb⟫_ℝ := by
  rw [S.koopman_indicator,event_inner]
  have he : S.sample p ⁻¹' block univ B =
      S.T (posNat p.third) ⁻¹' (S.T (legTwo p) ⁻¹' B ∩ B) := by
    ext x
    simp only [Action.sample,block,mem_preimage,mem_ofPred_eq,mem_univ,true_and,mid,right,
      mem_inter_iff,← S.mul,legTwo,div_mul_cancel]
  rw [he]
  exact congrArg ENNReal.toReal ((S.preserves _).measure_preimage
    (((S.preserves _).measurable hb).inter hb).nullMeasurableSet)

theorem pair_block (S : Action μ) (w : Weights) (hb : MeasurableSet B) :
    (w.law S).real (block univ B) = ⟪S.koopman.avg w legTwo (event μ hb),event μ hb⟫_ℝ := by
  rw [w.toReal_apply_law S (measurable_block MeasurableSet.univ hb),Unitary.inner_avg]
  exact w.mean_congr fun p _ => pair_coefficient S p hb

theorem ScalarLimit.pairs [F.NeBot] (h : ScalarLimit u F legTwo) : PairProperty u F := by
  intro V _ _ _ n _ ν _ T
  let _ : MeasurableSpace V := n
  refine ⟨factor T u F legTwo,factor_le,?_⟩
  intro B hb
  have hi : Integrable (B.indicator (fun _ => (1:ℝ))) ν := (integrable_const _).indicator hb
  exact (h.projection T hi (event_apply hb)).congr'
    (Eventually.of_forall fun i => (pair_block T (u i) hb).symm)

end Pythagorean.Spectrum
