import Pythagorean.FHRates

/-!
# The common distribution of the short prefix lengths
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

variable {K N D r : ℕ}

def size (K N r : ℕ) := min K (N/r)

def tail (K N D : ℕ) :=
  (∑ r ∈ Icc 1 N, clean K r * flag (D ≤ size K N r)) / (N:ℝ)

def bucket (K N D : ℕ) :=
  (∑ r ∈ Icc 1 N, clean K r * flag (size K N r = D)) / (N:ℝ) * D

theorem slice_limit (K : ℕ) (hd : 0 < D) (hl : D ≤ K) (N : ℕ) :
    tail K N D = mean ((N:ℝ)/D) (clean K)/D := by
  have ht : ((Icc 1 N).filter fun r => D ≤ size K N r) = interval ((N:ℝ)/D) := by
    ext r
    simp only [mem_filter,mem_Icc,size,le_min_iff,hl,true_and,interval]
    by_cases hr : 0 < r
    · rw [Nat.le_div_iff_mul_le hr,Nat.le_floor_iff (by positivity),le_div_iff₀'
        (by positivity : 0 < (D:ℝ)),← Nat.cast_mul,Nat.cast_le]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left _ hd).trans h.2⟩,h.2⟩⟩
    simp [show r = 0 by omega]
  simp only [tail,flag,mul_ite,mul_one,mul_zero,← sum_filter,ht,mean]
  rw [div_div,div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]

theorem tail_limit (K : ℕ) (hd : 0 < D) (hl : D ≤ K) :
    Tendsto (fun N => tail K N D) atTop (𝓝 (proportion K / D)) := by
  simp_rw [slice_limit K hd hl]
  exact ((scaled_mean K hd).comp tendsto_natCast_atTop_atTop).div_const _

theorem bucket_identity (K N D : ℕ) :
    bucket K N D = (tail K N D - tail K N (D+1))*D := by
  have he (r : ℕ) : flag (size K N r = D) =
      flag (D ≤ size K N r) - flag (D+1 ≤ size K N r) := by
    rcases lt_trichotomy (size K N r) D with h|h|h
    · simp [flag,show ¬ D ≤ size K N r by omega,show ¬ D+1 ≤ size K N r by omega,h.ne]
    · simp [flag,h]
    · simp [flag,h.ne',h.le,show D+1 ≤ size K N r by omega]
  simp only [bucket,tail,he,mul_sub,sum_sub_distrib,sub_div]

def allowance (K D : ℕ) := if D = K then proportion K else proportion K / (D+1:ℝ)

theorem bucket_limit (hd : 0 < D) (hl : D ≤ K) :
    Tendsto (fun N => bucket K N D) atTop (𝓝 (allowance K D)) := by
  simp_rw [bucket_identity]
  rcases hl.eq_or_lt with heq|h
  · subst K
    have he (N : ℕ) : tail D N (D+1) = 0 := by simp [tail,flag,size,le_min_iff]
    simp only [he,sub_zero,allowance,if_true]
    simpa only [div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
      using (tail_limit D hd le_rfl).mul_const (D:ℝ)
  have ht := ((tail_limit K hd hl).sub (tail_limit K (Nat.succ_pos D) h)).mul_const (D:ℝ)
  rw [allowance,if_neg h.ne,show proportion K/((D:ℝ)+1) =
    (proportion K/D - proportion K/((D+1:ℕ):ℝ))*D by
      rw [Nat.cast_add,Nat.cast_one]; field_simp; ring]
  exact ht

def budget (K D : ℕ) := 2 * (if D = K then proportion K else proportion K / D)

theorem budget_nn (K D : ℕ) : 0 ≤ budget K D := by
  have := proportion_nn K
  unfold budget
  split <;> positivity

theorem budget_sum (K : ℕ) : (∑ D ∈ Icc 1 K, budget K D) ≤ 4 := by
  have h (D : ℕ) (_ : D ∈ Icc 1 K) :
      budget K D ≤ 2*(if D = K then proportion K else 0) + 2*proportion K * (1/D) := by
    have hp := proportion_nn K
    unfold budget
    split
    · exact le_add_of_nonneg_right (by positivity)
    exact le_of_eq (by ring)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_ite_eq']
  have hi : (if K ∈ Icc 1 K then proportion K else 0) ≤ 1 := by
    have hq : proportion K ≤ 1 :=
      (mean_bounds (Nat.cast_pos.mpr (Nat.factorial_pos K))
        (f := clean K) fun n => flag_bounds _).2
    split <;> linarith
  rw [mul_assoc]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hi zero_le_two)
    (mul_le_mul_of_nonneg_left (rate_le K) zero_le_two)) (by norm_num)

theorem budget_small {D K : ℕ} (hd : 0 < D) :
    budget K D ≤ 2 * proportion K := by
  unfold budget
  split
  · exact le_rfl
  exact mul_le_mul_of_nonneg_left (div_le_self (proportion_nn _)
    (by exact_mod_cast hd : 1 ≤ (D:ℝ))) zero_le_two

theorem buckets_eventual (hk : 1 < K) :
    ∀ᶠ N in atTop, ∀ D ∈ Icc 1 K, bucket K N D ≤ budget K D := by
  have hp : 0 < proportion K := by
    by_contra! h
    have ht := rate_lower hk
    rw [rate,le_antisymm h (proportion_nn _),zero_mul] at ht
    norm_num at ht
  have ht (D : ℕ) (h : D ∈ Icc 1 K) : allowance K D < budget K D := by
    have hd : 0 < D := (mem_Icc.mp h).1
    unfold allowance budget
    split
    · linarith
    have hu := div_le_div_of_nonneg_left hp.le (Nat.cast_pos.mpr hd : (0:ℝ) < D)
      (le_add_of_nonneg_right zero_le_one)
    linarith [show 0 < proportion K / D by positivity]
  filter_upwards [eventually_all.mpr (fun D : Icc 1 K =>
    (bucket_limit (mem_Icc.mp D.property).1 (mem_Icc.mp D.property).2).eventually
      (gt_mem_nhds (ht D D.property)))] with N h
  exact fun D hD => (h ⟨D,hD⟩).le

end Sampling

end Pythagorean.Cube.FH
