import Pythagorean.SquareTensor
import Pythagorean.JointConditionalVector

/-!
# Equivariance of slices and the contraction of pure tensors
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Set Spectrum
open scoped InnerProductSpace

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {T : Action μ}

theorem inner_product (v w : Lp ℝ 2 μ) :
    ⟪v,w⟫_ℝ = ∫ x, v x * w x ∂μ := by
  rw [real_inner_comm,L2.inner_def]
  rfl

theorem integrable_product (v w : Lp ℝ 2 μ) :
    Integrable (fun x => v x * w x) μ :=
  L2.integrable_inner (𝕜 := ℝ) w v

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] (d : Copy.Base μ μ id U)

theorem slice_act (hi : T.Invariant U) (b : Test μ) (K : Lp ℝ 2 d.law) (q : D) :
    T.koopman.T q (slice d b K) =
      slice d (b.act T q) ((diagonal d hi).koopman.T q K) := by
  apply ext_inner_right ℝ
  intro w
  let v := T.koopman.T q⁻¹ w
  have hv : T.koopman.T q v = w := by
    unfold v
    rw [← T.koopman.mul,mul_inv_cancel,T.koopman.one]
  rw [← hv,LinearIsometry.inner_map_map,slice_inner,slice_inner,
    ← tensor_act d hi,LinearIsometry.inner_map_map]

def coeff (μ : Measure X) (U : MeasurableSpace X) (v w : Lp ℝ 2 μ) :=
  letI : MeasurableSpace X := m
  μ[fun x => v x * w x | U]

theorem tensor_pair (b c : Test μ) (v w : Lp ℝ 2 μ) :
    ⟪tensor d b v,tensor d c w⟫_ℝ =
      ∫ x, (v x * w x) * coeff μ U b.v c.v x ∂μ := by
  let g := fun t : X × X => (v t.1 * w t.1) * (b.v t.2 * c.v t.2)
  have he : (fun t => tensor d b v t * tensor d c w t) =ᵐ[d.law] g := by
    filter_upwards [tensor_apply d b v,tensor_apply d c w] with t h₁ h₂
    rw [h₁,h₂]
    unfold g
    ring
  have hi : Integrable g d.law :=
    (integrable_product (tensor d b v) (tensor d c w)).congr he
  rw [inner_product,integral_congr_ae he,Copy.Base.law,Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [d.kernel_integral (integrable_product b.v c.v)] with x hx
  dsimp only [g]
  dsimp only [Function.comp_apply,id_eq] at hx
  rw [integral_const_mul,hx]
  rfl

theorem slice_tensor (a b c : Test μ) :
    ⇑(slice d c (tensor d b a.v)) =ᵐ[μ] fun x => a.v x * coeff μ U b.v c.v x := by
  let v := Joint.project d.le (c.times b.v)
  have hv : ⇑v =ᵐ[μ] coeff μ U b.v c.v :=
    (Joint.project_apply d.le _).trans (condExp_congr_ae (c.times_apply b.v))
  have he : slice d c (tensor d b a.v) = a.times v := by
    apply ext_inner_right ℝ
    intro w
    rw [slice_inner,tensor_pair,inner_product]
    apply integral_congr_ae
    filter_upwards [a.times_apply v,hv] with x hx hy
    rw [hx,hy]
    ring
  rw [he]
  filter_upwards [a.times_apply v,hv] with x hx hy
  rw [hx,hy,mul_comm]

end Pythagorean.RelativeSquare

