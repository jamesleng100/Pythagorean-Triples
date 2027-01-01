import Pythagorean.FHSmallPart

/-!
# Natural density of integers with no small prime factor
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

theorem block_step {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ Icc 1 (n+1), f i = (∑ i ∈ Icc 1 n, f i) + f (n+1) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_insert,mem_Icc]
    omega
  rw [he,sum_insert (by simp),add_comm]

theorem blocks_add {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n m : ℕ) :
    ∑ i ∈ Icc 1 (n+m), f i =
      (∑ i ∈ Icc 1 n, f i) + ∑ i ∈ Icc 1 m, f (n+i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc,block_step,ih,block_step,add_assoc,Nat.add_assoc]

theorem periodic_discrepancy {q : ℕ} (hq : 0 < q) {f : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (hf : ∀ n, f (n+q) = f n) (N : ℕ) :
    |(∑ n ∈ Icc 1 N, f n) - (N:ℝ)*mean q f| ≤ q := by
  have hm := mean_bounds (Nat.cast_pos.mpr hq) hb
  have hq' : (q:ℝ)*mean q f = ∑ n ∈ Icc 1 q, f n := by
    rw [mean,interval,Nat.floor_natCast,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < q
    · have hl : 0 ≤ ∑ n ∈ Icc 1 N, f n := sum_nonneg fun n _ => (hb n).1
      have hu : (∑ n ∈ Icc 1 N, f n) ≤ N := by
        refine (sum_le_sum (s := Icc 1 N) fun n _ => (hb n).2).trans_eq ?_
        simp [Nat.card_Icc]
      have ha : (N:ℝ) ≤ q := by exact_mod_cast h.le
      exact abs_le.mpr ⟨by nlinarith [hm.2],by nlinarith [hm.1]⟩
    have he : (∑ n ∈ Icc 1 N, f n) =
        (∑ n ∈ Icc 1 q, f n) + ∑ n ∈ Icc 1 (N-q), f n := by
      have hx := blocks_add f q (N-q)
      rw [Nat.add_sub_of_le (not_lt.mp h)] at hx
      simpa only [add_comm q,hf] using hx
    have ht := ih (N-q) (by omega)
    rw [Nat.cast_sub (not_lt.mp h),sub_mul,hq'] at ht
    rw [he]
    refine le_trans (le_of_eq (congrArg abs ?_)) ht
    ring

theorem periodic_limit {q : ℕ} (hq : 0 < q) {f : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (hf : ∀ n, f (n+q) = f n) :
    Tendsto (fun X => mean X f) atTop (𝓝 (mean q f)) := by
  have hc := one_limit.mul (tendsto_const_nhds (x := mean q f))
  rw [one_mul] at hc
  have ht := (tendsto_const_nhds (x := (q:ℝ))).div_atTop
    (show Tendsto (fun X : ℝ => X) atTop atTop from tendsto_id)
  have he : Tendsto (fun X => mean X f - mean X (fun _ => 1) * mean q f) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun X => abs_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop 0] with X hx
    rw [mean_const,mul_one,mean,interval,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right (periodic_discrepancy hq hb hf _) hx.le
  simpa only [sub_add_cancel,zero_add] using he.add hc

def clean (K n : ℕ) := flag (n.Coprime K.factorial)
def proportion (K : ℕ) := mean K.factorial (clean K)

theorem clean_limit (K : ℕ) :
    Tendsto (fun X => mean X (clean K)) atTop (𝓝 (proportion K)) :=
  periodic_limit (Nat.factorial_pos _) (fun _ => flag_bounds _)
    (fun n => by simp only [clean,Nat.coprime_add_self_left])

theorem proportion_nn (K : ℕ) : 0 ≤ proportion K :=
  (mean_bounds (Nat.cast_pos.mpr (Nat.factorial_pos K))
    (f := clean K) fun n => flag_bounds _).1

theorem scaled_mean (K : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (fun X : ℝ => mean (X/d) (clean K)) atTop (𝓝 (proportion K)) := by
  refine (clean_limit K).comp (show Tendsto (fun x : ℝ => x/d) atTop atTop from ?_)
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a*d)] with X hx
  exact (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr hx

end Sampling

end Pythagorean.Cube.FH
