import Pythagorean.FHRates

/-!
# Weak decorrelation of widely separated samples
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

theorem weighted_upper {u : ℕ → ℝ} {C : ℝ} (h : ∀ n : ℕ, (∑ i ∈ Icc 1 n, u i) ≤ C)
    (n : ℕ) : (∑ i ∈ Icc 1 n, u i / i) ≤ C := by
  have he (k : ℕ) : (∑ i ∈ Icc 1 k, u i/i) ≤
      C - (C - ∑ i ∈ Icc 1 k, u i)/((k:ℝ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [block_step (fun i => u i/i),Nat.cast_succ]
      have ht := div_le_div_of_nonneg_left (sub_nonneg.mpr (h (k+1)))
        (by positivity : 0 < (k:ℝ)+1) (le_add_of_nonneg_right zero_le_one)
      rw [block_step u] at ht ⊢
      linarith only [ht,ih,show (C - ((∑ i ∈ Icc 1 k, u i)+u (k+1)))/((k:ℝ)+1) =
        (C - ∑ i ∈ Icc 1 k, u i)/((k:ℝ)+1) - u (k+1)/((k:ℝ)+1) by rw [← sub_div]; ring]
  exact (he n).trans (sub_le_self _ (div_nonneg (sub_nonneg.mpr (h n)) (by positivity)))

theorem eventual_upper (K : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ C : ℝ, ∀ L : ℕ,
      (∑ d ∈ Icc 1 L, sample K d/d) ≤ C + (rate K + η) * H L := by
  obtain ⟨X,hX⟩ := eventually_atTop.1
    ((sample_limit K).eventually (gt_mem_nhds (lt_add_of_pos_right (rate K) he)))
  obtain ⟨B,hB⟩ := exists_nat_gt X
  let u := fun n => sample K n - (rate K + η)
  let C := ∑ i ∈ Icc 1 B, |u i|
  have hb : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  have hh (n : ℕ) : (∑ i ∈ Icc 1 n, u i) ≤ C := by
    rcases le_or_gt n B with hl|hl
    · exact (sum_le_sum (s := Icc 1 n) fun i _ => le_abs_self (u i)).trans
        (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hl) (fun i _ _ => abs_nonneg _))
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
    have ht : mean n (sample K) < rate K + η := hX n (hB.le.trans (Nat.cast_le.mpr hl.le))
    rw [mean,interval,Nat.floor_natCast,div_lt_iff₀ hp] at ht
    simp only [u,sum_sub_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    linarith
  refine ⟨C,fun L => ?_⟩
  have h := weighted_upper hh L
  simp only [u,sub_div,sum_sub_distrib,div_eq_mul_one_div (rate K + η) _,← mul_sum] at h
  unfold H
  linarith

theorem overlap_upper (K : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ L in atTop, proportion L * (∑ d ∈ Icc 1 L, sample K d/d) < rate L * rate K + η := by
  obtain ⟨C,hC⟩ := eventual_upper K (half_pos he)
  have h := proportion_small.mul_const C
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos he))] with L hl
  have hu := mul_le_mul_of_nonneg_left (hC L) (proportion_nn L)
  have hb := mul_le_mul_of_nonneg_right (rate_le L) (half_pos he).le
  unfold rate at hu hb ⊢
  linarith only [hu,hb,show proportion L*C < η/2 from hl]

def center (K n : ℕ) := sample K n - rate K

theorem center_limit {K L : ℕ} (hl : K ≤ L) :
    Tendsto (fun X => mean X (fun n => center L n * center K n)) atTop
      (𝓝 (proportion L * (∑ d ∈ Icc 1 L, sample K d/d) - rate L * rate K)) := by
  have ht := (((joint_limit hl).sub ((sample_limit K).const_mul (rate L))).sub
      ((sample_limit L).const_mul (rate K))).add (one_limit.const_mul (rate L * rate K))
  have he (X : ℝ) : mean X (fun n => center L n * center K n) =
      mean X (fun n => sample L n * sample K n) - rate L * mean X (sample K) -
        rate K * mean X (sample L) + rate L * rate K * mean X (fun _ => 1) := by
    rw [← PrimeScale.mean_mul,← PrimeScale.mean_mul,← PrimeScale.mean_mul,
      ← PrimeScale.mean_sub,← PrimeScale.mean_sub,← PrimeScale.mean_add]
    apply congrArg (mean X)
    funext n
    unfold center
    ring
  simp only [he]
  convert ht using 2
  ring

theorem center_bound {K : ℕ} (hk : 1 < K) (n : ℕ) : center K n ^ 2 ≤ 1 := by
  have hb := sample_bounds K n
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (by
    unfold center
    constructor <;> linarith [rate_lower hk,rate_le K,hb.1,hb.2]))

theorem cross_eventually (K : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ L in atTop, ∀ᶠ X in atTop, mean X (fun n => center L n * center K n) ≤ η := by
  filter_upwards [eventually_ge_atTop K,overlap_upper K he] with L hL hl
  exact ((center_limit hL).eventually (gt_mem_nhds
    (sub_lt_iff_lt_add'.mpr hl))).mono fun X h => h.le

end Sampling

end Pythagorean.Cube.FH
