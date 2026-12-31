import Pythagorean.Polynomial
import Pythagorean.Gram

/-!
# Mean squared displacement and the fixed space
-/

noncomputable section

namespace Pythagorean.Spectrum.Unitary

open Filter Pythagorean.Spectrum.Polynomial
open scoped Topology InnerProductSpace

variable {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Unitary V)
  {u : ι → Weights} {F : Filter ι} {r : Param → D}

/-- The mean of the isometries indexed by one of the three ratios. -/
def avg (w : Weights) (r : Param → D) (v : V) := (average w r).apply S v

def Fixed (u : ι → Weights) (F : Filter ι) (r : Param → D) (v : V) : Prop :=
  Tendsto (fun i => S.avg (u i) r v) F (𝓝 v)

theorem inner_avg (w : Weights) (r : Param → D) (v g : V) :
    ⟪S.avg w r v,g⟫_ℝ = w.mean fun p => ⟪S.T (r p) v,g⟫_ℝ := by
  simp only [avg,Polynomial.apply,average,sum_inner,real_inner_smul_left,Weights.mean]

def energy (w : Weights) (r : Param → D) (v : V) :=
  w.mean fun p => ‖S.T (r p) v - v‖^2

theorem energy_formula (w : Weights) (r : Param → D) (v : V) :
    S.energy w r v = 2 * ‖v‖^2 - 2 * ⟪S.avg w r v,v⟫_ℝ := by
  have he (p : Param) : ‖S.T (r p) v - v‖^2 = 2 * ‖v‖^2 - 2 * ⟪S.T (r p) v,v⟫_ℝ := by
    rw [norm_sub_sq_real,LinearIsometry.norm_map]
    ring
  simp only [energy,he,Weights.mean_sub,Weights.mean_const,Weights.mean_mul,inner_avg]

theorem avg_error (w : Weights) (r : Param → D) (v : V) :
    ‖S.avg w r v - v‖^2 ≤ S.energy w r v := by
  have h : ‖S.avg w r v‖ ≤ ‖v‖ := bound S w r v
  rw [norm_sub_sq_real,energy_formula]
  nlinarith [norm_nonneg (S.avg w r v)]

theorem fixed_iff_energy (v : V) :
    S.Fixed u F r v ↔ Tendsto (fun i => S.energy (u i) r v) F (𝓝 0) := by
  constructor
  · intro h
    unfold Fixed at h
    have ht := ((h.inner (tendsto_const_nhds (x := v))).const_mul (2:ℝ)).const_sub (2 * ‖v‖^2)
    rw [real_inner_self_eq_norm_sq,sub_self] at ht
    exact ht.congr' (Eventually.of_forall fun i => (S.energy_formula (u i) r v).symm)
  · intro h
    have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => sq_nonneg _) (fun i => S.avg_error (u i) r v)
    rw [Fixed,tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using ht.sqrt

theorem inner_error (w : Weights) (r : Param → D) (v g : V) :
    |⟪S.avg w r v,g⟫_ℝ - ⟪v,g⟫_ℝ| ≤ ‖v‖ * Real.sqrt (S.energy w r g) := by
  let f := fun p => ‖S.T (r p) g - g‖
  have hs : w.mean f ≤ Real.sqrt (S.energy w r g) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (w.square_mean_le f)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  rw [inner_avg,← w.mean_const ⟪v,g⟫_ℝ,← Weights.mean_sub,← Weights.mean_mul]
  refine (w.abs_mean _).trans (w.mean_mono fun p => ?_)
  have hh := abs_real_inner_le_norm (S.T (r p) v) (g - S.T (r p) g)
  rw [inner_sub_right,LinearIsometry.inner_map_map,LinearIsometry.norm_map,norm_sub_rev] at hh
  exact hh

variable {S} {v g x : V}

theorem Fixed.inner [F.NeBot] (hx : S.Fixed u F r x)
    (hg : Tendsto (fun i => S.avg (u i) r v) F (𝓝 g)) : ⟪g,x⟫_ℝ = ⟪v,x⟫_ℝ := by
  have ht := (((S.fixed_iff_energy x).mp hx).sqrt).const_mul ‖v‖
  rw [Real.sqrt_zero,mul_zero] at ht
  have hm := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => abs_nonneg _) (fun i => S.inner_error (u i) r v x)
  have he := tendsto_nhds_unique
    (((hg.inner (tendsto_const_nhds (x := x))).sub_const ⟪v,x⟫_ℝ).abs) hm
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

end Pythagorean.Spectrum.Unitary
