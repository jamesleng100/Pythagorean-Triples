import Pythagorean.JointVectorMean
import Pythagorean.JointKernel

/-!
# A vector fixed by the second-leg averages changes little on a refreshed first leg
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Sieve Successive Concentration Spectrum Spectrum.Polynomial
open scoped Topology

abbrev s (i : Five) (x : Sample i) := legOne (shape i x)
abbrev t (i : Five) (x : Sample i) := legTwo (shape i x)

def step (q : D) : Polynomial := ⟨Unit,Finset.univ,fun _ => q,fun _ => 1⟩

theorem step_symbol (q : D) (ω : Ω) : (step q).symbol ω = value q ω := by
  simp [step,symbol]

def changeFirst (i : Five) (x : Sample i × Sample i) : Polynomial :=
  ((step (s i x.1)).sub (step (s i (refresh i x.1 x.2)))).mul (average (weights i) legTwo)

theorem changed_symbol (i : Five) (x : Sample i × Sample i) (ω : Ω) :
    (changeFirst i x).symbol ω =
      (value (s i x.1) ω - value (s i (refresh i x.1 x.2)) ω) *
        (average (weights i) legTwo).symbol ω := by
  rw [changeFirst,symbol_mul,symbol_sub,step_symbol,step_symbol]

theorem changed_bound (i : Five) (x : Sample i × Sample i) (ω : Ω) :
    ‖(changeFirst i x).symbol ω‖ ≤ 2 * ‖(average (weights i) legTwo).symbol ω‖ := by
  rw [changed_symbol,norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  simp only [value,Circle.norm_coe]
  norm_num

theorem changed_limit (hs : Cube.Structure) (ω : Ω) :
    Tendsto (fun i => avg fun x => ‖(changeFirst i x).symbol ω‖) five (𝓝 0) := by
  by_cases hl : LocalCharacter (phase ω)
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [local_refresh hl (half_pos he)] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (avg_nonneg fun _ => norm_nonneg _)]
    refine lt_of_le_of_lt (avg_le fun x => ?_) (half_lt_self he)
    rw [changed_symbol,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (symbol_bound _ _ _)).trans (hi x.1 x.2).le
  have hu := (hs.scalar_cancellation ω hl).norm.const_mul (2:ℝ)
  rw [norm_zero,mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => avg_nonneg fun _ => norm_nonneg _) (fun i => avg_le fun x => changed_bound i x ω)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem step_apply (q : D) (S : Spectrum.Unitary V) (v : V) : (step q).apply S v = S.T q v := by
  simp [step,Polynomial.apply]

theorem smoothed_refresh (hs : Cube.Structure) (S : Spectrum.Unitary V) (v : V) :
    Tendsto (fun i => avg (fun x : Sample i × Sample i =>
      ‖S.T (s i x.1) (S.avg (weights i) legTwo v) -
        S.T (s i (refresh i x.1 x.2)) (S.avg (weights i) legTwo v)‖)) five (𝓝 0) := by
  have hh (i x ω) : ‖(changeFirst i x).symbol ω‖ ≤ 2 :=
    (changed_bound i x ω).trans (mul_le_of_le_one_right (by norm_num) (symbol_bound _ _ _))
  simpa only [changeFirst,apply_mul,apply_sub,step_apply,Unitary.avg] using
    lift_family S v changeFirst hh (changed_limit hs)

theorem fixed_refresh (hs : Cube.Structure) {S : Spectrum.Unitary V} {v : V}
    (hv : S.Fixed weights five legTwo v) :
    Tendsto (fun i => avg (fun x : Sample i × Sample i =>
      ‖S.T (s i x.1) v - S.T (s i (refresh i x.1 x.2)) v‖)) five (𝓝 0) := by
  unfold Unitary.Fixed at hv
  have ht := (smoothed_refresh hs S v).add (((hv.sub_const v).norm).const_mul (2:ℝ))
  rw [sub_self,norm_zero,mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => avg_nonneg fun _ => norm_nonneg _) (fun i => ?_)
  let u := S.avg (weights i) legTwo v
  rw [← avg_const (I := Sample i × Sample i) (2 * ‖u-v‖),← avg_add]
  refine avg_mono fun x => ?_
  let a := s i x.1
  let b := s i (refresh i x.1 x.2)
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (S.T a v) (S.T a u) (S.T b v)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (S.T a u) (S.T b u) (S.T b v)
  rw [← map_sub,LinearIsometry.norm_map,norm_sub_rev v u] at h₁
  rw [← map_sub (S.T b),LinearIsometry.norm_map] at h₂
  change ‖S.T a v - S.T b v‖ ≤ ‖S.T a u - S.T b u‖ + 2 * ‖u-v‖
  linarith

end Pythagorean.Joint

