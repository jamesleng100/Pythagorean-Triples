import Pythagorean.SquareApproximation
import Pythagorean.Detection
import Pythagorean.JointProjection

/-!
# The relative square has no surviving centred diagonal tensor

This argument applies whenever the scalar limit is a projection and
the base is closed under approximation along the same family.
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Spectrum Relative Joint
open scoped Topology InnerProductSpace

variable {X ι : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}
  (d : Copy.Base μ μ id U) (hi : T.Invariant U) (b : Test μ)
  (w : Family ι)

theorem fixed_projection_zero (hc : Family.ClosedFactor T w U)
    (hs : ScalarLimit w.u w.lim w.r) (hb : Centered μ U (⇑b.v)) :
    Tendsto (fun i => meanTensor d hi b (w.u i) w.r) w.lim (𝓝 0) := by
  let R := (diagonal d hi).koopman
  obtain ⟨K,hK⟩ := R.strong_limit hs (tensor d b b.v)
  have h₁ := R.fixed_limit hs hK
  have hm := slice_measurable d hi b w hc hK h₁
  have hz : ⟪slice d b K,b.v⟫_ℝ = 0 := by
    rw [inner_product]
    exact hb.annihilates d.le ((Lp.memLp b.v).integrable fact_one_le_two_ennreal.elim)
      hm (integrable_product _ _)
  have he := h₁.inner hK
  rw [real_inner_comm K (tensor d b b.v),← slice_inner,hz] at he
  have : K = 0 := inner_self_eq_zero.mp he
  exact this ▸ hK

theorem invariant_inner_zero (hc : Family.ClosedFactor T w U)
    (hs : ScalarLimit w.u w.lim w.r) (hb : Centered μ U (⇑b.v))
    (g : Lp ℝ 2 d.law) (hg : ∀ q, (diagonal d hi).koopman.T q g = g) :
    ⟪tensor d b b.v,g⟫_ℝ = 0 := by
  have hx : (diagonal d hi).koopman.Fixed w.u w.lim w.r g := Unitary.fixed_of_invariant hg
  have he := hx.inner (fixed_projection_zero d hi b w hc hs hb)
  rw [inner_zero_left] at he
  exact he.symm

theorem all_ratios (hc : Family.ClosedFactor T w U)
    (hs : ScalarLimit w.u w.lim w.r) (hb : Centered μ U (⇑b.v))
    {r : Param → D} (hr : HaarLimit r) :
    Tendsto (fun i => meanTensor d hi b (Sieve.weights i) r) Successive.five (𝓝 0) :=
  haar_orthogonal hr (invariant_inner_zero d hi b w hc hs hb)

theorem diagonal_pair (c : Test μ) :
    ⟪tensor d b b.v,tensor d c c.v⟫_ℝ = ∫ x, (coeff μ U b.v c.v x)^2 ∂μ := by
  let v := c.times b.v
  let g := project d.le v
  have h₁ : ⇑v =ᵐ[μ] fun x => b.v x * c.v x := c.times_apply b.v
  have h₂ : ⇑g =ᵐ[μ] coeff μ U b.v c.v :=
    (project_apply d.le v).trans (condExp_congr_ae h₁)
  have he : ⟪g,g⟫_ℝ = ⟪v,g⟫_ℝ := project_inner d.le v g (project_measurable d.le v)
  rw [tensor_pair]
  calc
    _ = ⟪v,g⟫_ℝ := by
      rw [inner_product]
      exact integral_congr_ae ((h₁.mul h₂).symm)
    _ = _ := by
      rw [← he,real_inner_self_eq_norm_sq,sq_integral]
      exact integral_congr_ae (h₂.mono fun _ hx => congrArg (fun y => y^2) hx)

include d hi in
theorem double_limit (hc : Family.ClosedFactor T w U)
    (hs : ScalarLimit w.u w.lim w.r) (hb : Centered μ U (⇑b.v)) (c : Test μ) :
    Tendsto (fun i => (w.u i).mean fun p => (w.u i).mean fun q =>
      ∫ x, (coeff μ U (b.act T (w.r p)).v (c.act T (w.r q)).v x)^2 ∂μ) w.lim (𝓝 0) := by
  let R := (diagonal d hi).koopman
  obtain ⟨g,hg⟩ := R.strong_limit hs (tensor d c c.v)
  have ht : Tendsto (fun i => ⟪meanTensor d hi b (w.u i) w.r,
      meanTensor d hi c (w.u i) w.r⟫_ℝ) w.lim (𝓝 ⟪(0 : Lp ℝ 2 d.law),g⟫_ℝ) :=
    (fixed_projection_zero d hi b w hc hs hb).inner hg
  rw [inner_zero_left] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [meanTensor,meanTensor,Unitary.inner_avg]
  refine (w.u i).mean_congr fun p _ => ?_
  rw [real_inner_comm,Unitary.inner_avg]
  refine (w.u i).mean_congr fun q _ => ?_
  rw [real_inner_comm,tensor_act,tensor_act]
  exact diagonal_pair d (b.act T (w.r p)) (c.act T (w.r q))

end Pythagorean.RelativeSquare

