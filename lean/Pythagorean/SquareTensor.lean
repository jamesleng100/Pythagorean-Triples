import Pythagorean.SquareMultiplier
import Pythagorean.CopyAction

/-!
# Tensoring and slicing in the relative square

Fix the second test to obtain a bounded operator into L² of the
relative square. Its adjoint gives a slice of any square kernel.
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Set Spectrum
open scoped InnerProductSpace

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}
  (d : Copy.Base μ μ id U)

def square (hu : U ≤ m) (μ : Measure X) : Copy.Base μ μ id U :=
  ⟨hu,MeasurePreserving.id _⟩

def diagonal (hi : T.Invariant U) : Action d.law :=
  d.action (S := T) hi (fun _ => Eventually.of_forall fun _ => rfl)

def tensor (b : Test μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 d.law :=
  (b.lift d.second).multiplier.comp (Joint.pull d.first).toContinuousLinearMap

theorem tensor_apply (b : Test μ) (v : Lp ℝ 2 μ) :
    ⇑(tensor d b v) =ᵐ[d.law] fun t => v t.1 * b.v t.2 := by
  refine ((b.lift d.second).times_apply (Joint.pull d.first v)).trans ?_
  filter_upwards [Joint.pull_apply d.first v,Joint.pull_apply d.second b.v] with t h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

theorem tensor_norm (b : Test μ) : ‖tensor d b‖ ≤ b.bound := by
  refine (tensor d b).opNorm_le_bound b.positive.le (fun v => ?_)
  have hh := (b.lift d.second).times_norm (Joint.pull d.first v)
  rw [LinearIsometry.norm_map] at hh
  exact hh

def slice (b : Test μ) : Lp ℝ 2 d.law →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.adjoint (tensor d b)

theorem slice_inner (b : Test μ) (K : Lp ℝ 2 d.law) (v : Lp ℝ 2 μ) :
    ⟪slice d b K,v⟫_ℝ = ⟪K,tensor d b v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem slice_norm (b : Test μ) (K : Lp ℝ 2 d.law) :
    ‖slice d b K‖ ≤ b.bound * ‖K‖ := by
  refine ((slice d b).le_opNorm K).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [slice,LinearIsometryEquiv.norm_map]
  exact tensor_norm d b

theorem tensor_act (hi : T.Invariant U) (b : Test μ) (v : Lp ℝ 2 μ) (q : D) :
    (diagonal d hi).koopman.T q (tensor d b v) = tensor d (b.act T q) (T.koopman.T q v) := by
  apply Lp.ext
  refine ((diagonal d hi).koopman_apply _ _).trans ?_
  refine EventuallyEq.trans ?_ (tensor_apply d _ _).symm
  filter_upwards [((diagonal d hi).preserves q).quasiMeasurePreserving.ae (tensor_apply d b v),
    d.first.quasiMeasurePreserving.ae (T.koopman_apply q v),
    d.second.quasiMeasurePreserving.ae (b.act_apply T q)] with t h h₁ h₂
  exact h.trans (congrArg₂ (· * ·) h₁ h₂).symm

end Pythagorean.RelativeSquare

