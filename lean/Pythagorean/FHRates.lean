import Pythagorean.FHSample

/-!
# Elementary uniform bounds for the sampling density
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

variable {K : ℕ}

theorem H_pos (hk : 0 < K) : 1 ≤ H K := by
  have h : (1:ℕ) ∈ Icc 1 K := mem_Icc.mpr ⟨le_rfl,hk⟩
  simpa only [H,Nat.cast_one,div_one] using
    (single_le_sum (f := fun d : ℕ => 1/(d:ℝ)) (fun _ _ => by positivity) h)

theorem H_harmonic (K : ℕ) : H K = (harmonic K:ℝ) := by
  simp [H,harmonic_eq_sum_Icc,one_div]

theorem H_grows : Tendsto H atTop atTop := by
  refine tendsto_atTop_mono (f := fun K : ℕ => Real.log K) (fun K => ?_)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [H_harmonic]
  simpa only [Nat.floor_natCast] using log_le_harmonic_floor K (Nat.cast_nonneg K)

theorem H_power (hk : 0 < K) : H (K^8) ≤ 9 * H K := by
  have hb : Real.log K ≤ H K := by
    rw [H_harmonic]
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor K (Nat.cast_nonneg K)
  have ht := harmonic_le_one_add_log (K^8)
  rw [← H_harmonic,Nat.cast_pow,Real.log_pow] at ht
  norm_num at ht
  linarith [H_pos hk]

theorem count_many (hk : 1 < K) : (1:ℝ)/2 ≤ proportion K * H (K^8) := by
  have h := count_limit K (K^8) (fun _ => 1) (fun _ _ _ _ _ => rfl)
  refine ge_of_tendsto (h.comp
    (show Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop from tendsto_natCast_atTop_atTop)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [Function.comp_apply,mean,interval,Nat.floor_natCast,mul_one]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < N)]
  refine le_trans ?_ (sum_le_sum (s := Icc 1 N) (fun n hn => many_count K (K^8)
    (mem_Icc.mp hn).1))
  have hs : (∑ n ∈ Icc 1 N, flag (smallPart K n ≤ K^8)) =
      ∑ _ ∈ (Icc 1 N).filter (fun n => smallPart K n ≤ K^8), (1:ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : smallPart K n ≤ K^8 <;> simp [flag,h]
  rw [hs,sum_const,nsmul_eq_mul,mul_one]
  have ht : (N:ℝ) ≤ 2 * (((Icc 1 N).filter fun n => smallPart K n ≤ K^8).card:ℝ) :=
    by exact_mod_cast many_small hk N
  linarith

theorem rate_le (K : ℕ) : rate K ≤ 1 := by
  apply le_of_tendsto (sample_limit K)
  filter_upwards [eventually_gt_atTop 0] with X hx
  exact (mean_bounds hx (sample_bounds K)).2

theorem rate_lower (hk : 1 < K) : 1/18 ≤ rate K := by
  have h := (count_many hk).trans (mul_le_mul_of_nonneg_left
    (H_power (by omega : 0 < K)) (proportion_nn K))
  unfold rate
  linarith

theorem proportion_small : Tendsto proportion atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall proportion_nn) ?_
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop H_grows)
  filter_upwards [eventually_gt_atTop 0] with K hk
  exact (le_div_iff₀ (zero_lt_one.trans_le (H_pos hk))).mpr (rate_le K)

end Sampling

end Pythagorean.Cube.FH
