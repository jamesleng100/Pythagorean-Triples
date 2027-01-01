import Pythagorean.SquareSlices
import Pythagorean.StrongAverage

/-!
# Finite expansions of slices of averaged pure tensors

The templates are translates sampled in a single fixed average. Their
coefficients vary over the base and stay uniformly bounded.
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Set Spectrum
open scoped InnerProductSpace Topology

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}

theorem coeff_bound (U : MeasurableSpace X) (b c : @Test X m μ) :
    letI : MeasurableSpace X := m
    ∀ᵐ x ∂μ, |coeff μ U b.v c.v x| ≤ b.bound * c.bound := by
  letI : MeasurableSpace X := m
  apply ae_bdd_abs_condExp_of_ae_bdd_abs
  filter_upwards [b.bounded,c.bounded] with x hx hy
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) b.positive.le

variable [StandardBorelSpace X] (d : Copy.Base μ μ id U) (hi : T.Invariant U)
  (b : Test μ) (w : Weights) (r : Param → D)

def meanTensor := (diagonal d hi).koopman.avg w r (tensor d b b.v)

def expansion (T : Action μ) (U : MeasurableSpace X) (b : @Test X m μ)
    (w : Weights) (r : Param → D) (q : D) (x : X) :=
  letI : MeasurableSpace X := m
  w.mean fun p => (b.act T (r p)).v x * coeff μ U (b.act T (r p)).v (b.act T q).v x

theorem finite_slice (q : D) :
    ⇑(slice d (b.act T q) (meanTensor d hi b w r)) =ᵐ[μ] expansion T U b w r q := by
  let a (p : Param) := b.act T (r p)
  let c := b.act T q
  let g (p : Param) := (w.mass p).toReal • slice d c (tensor d (a p) (a p).v)
  have he : slice d (b.act T q) (meanTensor d hi b w r) = ∑ p ∈ w.shapes, g p := by
    simp only [meanTensor,Unitary.avg,Polynomial.average,Polynomial.apply,map_sum,map_smul,
      tensor_act d hi]
    rfl
  rw [he]
  have hh (p : w.shapes) : ∀ᵐ x ∂μ, g p x =
      (w.mass p).toReal * ((a p).v x * coeff μ U (a p).v c.v x) := by
    filter_upwards [Lp.coeFn_smul (w.mass p).toReal (slice d c (tensor d (a p) (a p).v)),
      slice_tensor d (a p) (a p) c] with x h₁ h₂
    simp only [g,h₁,Pi.smul_apply,h₂,smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum w.shapes g,ae_all_iff.mpr hh] with x hx hy
  rw [hx]
  exact Finset.sum_congr rfl fun p hp => hy ⟨p,hp⟩

theorem slice_error (K L : Lp ℝ 2 d.law) (q : D) :
    ‖T.koopman.T q (slice d b K) - slice d (b.act T q) L‖ ≤
      b.bound * (‖(diagonal d hi).koopman.T q K - K‖ + ‖K - L‖) := by
  rw [slice_act d hi,← map_sub]
  refine (slice_norm d _ _).trans (mul_le_mul_of_nonneg_left ?_ b.positive.le)
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem fixed_error {ι : Type} {u : ι → Weights} {F : Filter ι} {K : Lp ℝ 2 d.law}
    (hK : (diagonal d hi).koopman.Fixed u F r K) :
    Tendsto (fun i => (u i).mean fun p =>
      ‖(diagonal d hi).koopman.T (r p) K - K‖) F (𝓝 0) := by
  apply tendsto_sq_norm_zero
  have ht := ((diagonal d hi).koopman.fixed_iff_energy K).mp hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => sq_nonneg _) fun i => ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact (u i).square_mean_le _

end Pythagorean.RelativeSquare

