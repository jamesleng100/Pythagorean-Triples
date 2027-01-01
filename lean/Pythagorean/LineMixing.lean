import Pythagorean.LawRatios

/-!
# Two-slot mixing with an arbitrary varying base coefficient

The partner in the conditional correlation may be any bounded
function. This permits testing the real and imaginary coordinates
of a phase against a second phase.
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open MeasureTheory Filter Set Spectrum Joint Relative Successive Sieve
open scoped InnerProductSpace Topology

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (T : Action μ) (hu : U ≤ m) (b c : Test μ)

def mixValue (q : D) : ℝ := ‖project hu (c.times (b.act T q).v)‖

theorem mix_value_sq (q : D) :
    (mixValue T hu b c q)^2 = ∫ x, (coeff μ U (b.act T q).v c.v x)^2 ∂μ := by
  have he : ⇑(project hu (c.times (b.act T q).v)) =ᵐ[μ] coeff μ U (b.act T q).v c.v :=
    (project_apply hu _).trans (condExp_congr_ae (c.times_apply _))
  rw [mixValue,sq_integral]
  exact integral_congr_ae (he.mono fun _ h => congrArg (fun y => y^2) h)

theorem mix_limit [StandardBorelSpace X] (hs : Cube.Structure)
    (hc : Family.ClosedFactor T secondFamily U) (hz : Centered μ U (⇑b.v))
    {i j : Position} (hij : i ≠ j) :
    Tendsto (fun k => (weights k).mean fun p => mixValue T hu b c (i.quot j p)) five (𝓝 0) := by
  let d := square hu μ
  let v := tensor d c c.v
  have ht := six_ratios d hc.2.1 b hs hc hz hij
  have hh : Tendsto (fun k => ⟪meanTensor d hc.2.1 b (weights k) (i.quot j),v⟫_ℝ)
      five (𝓝 ⟪(0 : Lp ℝ 2 d.law),v⟫_ℝ) := ht.inner (tendsto_const_nhds (x := v))
  rw [inner_zero_left] at hh
  apply tendsto_sq_norm_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun k => sq_nonneg _) fun k => ?_
  rw [Real.norm_eq_abs,sq_abs,meanTensor,Unitary.inner_avg]
  refine ((weights k).square_mean_le _).trans_eq ((weights k).mean_congr fun p _ => ?_)
  rw [mix_value_sq,tensor_act]
  exact (diagonal_pair d (b.act T _) c).symm

theorem pair_bound (q : D) {w : X → ℝ} (hm : Measurable[U,inferInstance] w)
    (hw : ∀ x, |w x| ≤ 1) :
    |∫ x, w x * ((b.act T q).v x * c.v x) ∂μ| ≤ mixValue T hu b c q := by
  let f := c.times (b.act T q).v
  have ha : MemLp w 2 μ := MemLp.of_bound (hm.mono hu le_rfl).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hw x)
  let v := ha.toLp w
  have hv : AEStronglyMeasurable[U] (⇑v) μ :=
    hm.aestronglyMeasurable.congr ha.coeFn_toLp.symm
  have hv' : ‖v‖ ≤ 1 := by
    have ht : ‖v‖^2 ≤ (1:ℝ)^2 := by
      rw [sq_integral]
      have hi : Integrable (fun x => (v x)^2) μ := by simpa only [sq] using integrable_product v v
      refine (integral_mono_ae hi (integrable_const ((1:ℝ)^2)) ?_).trans_eq ?_
      · filter_upwards [ha.coeFn_toLp] with x hx
        change (v x)^2 ≤ (1:ℝ)^2
        rw [show v x = w x from hx]
        exact sq_le_sq.mpr ((hw x).trans (le_abs_self _))
      rw [integral_const,probReal_univ,one_smul]
    exact le_of_sq_le_sq ht zero_le_one
  have he : (∫ x, w x * ((b.act T q).v x * c.v x) ∂μ) = ⟪f,v⟫_ℝ := by
    rw [real_inner_comm,inner_product]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp,c.times_apply (b.act T q).v] with x hx hy
    exact congrArg₂ (· * ·) hx.symm hy.symm
  rw [he,← project_inner hu f v hv]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv')

end Pythagorean.RelativeSquare

