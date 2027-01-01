import Pythagorean.FHMix

/-!
# Enough sampling cutoffs to recover every bounded test
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open PrimeScale

namespace Sampling

def deviation (S : Finset ℕ) (n : ℕ) := ∑ K ∈ S, center K n

def GoodAverage (S : Finset ℕ) :=
  ∀ᶠ X in atTop, mean X (fun n => deviation S n ^ 2) ≤ 2 * S.card

theorem variance_step {S : Finset ℕ} (hs : GoodAverage S) {L : ℕ} (hl : 1 < L)
    (hn : L ∉ S) (h :
      ∀ᶠ X in atTop, ∀ K : S, mean X (fun n => center L n * center K n) ≤
        1/(2*((S.card:ℝ)+1))) : GoodAverage (insert L S) := by
  filter_upwards [hs,h,eventually_gt_atTop 0] with X hx hX hp
  have hc : mean X (fun n => center L n ^ 2) ≤ 1 :=
    (mean_bounds hp (fun n => ⟨sq_nonneg _,center_bound hl n⟩)).2
  have hb : mean X (fun n => center L n * deviation S n) ≤ 1/2 := by
    simp only [deviation,mul_sum,PrimeScale.mean_sum]
    refine (sum_le_sum (s := S) (fun K hK => hX ⟨K,hK⟩)).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith
  have ht (n : ℕ) : deviation (insert L S) n ^ 2 =
      center L n ^ 2 + deviation S n ^ 2 + 2*(center L n * deviation S n) := by
    rw [deviation,sum_insert hn,deviation]
    ring
  simp only [ht,PrimeScale.mean_add,PrimeScale.mean_mul,card_insert_of_notMem hn,Nat.cast_add,
    Nat.cast_one]
  linarith

theorem samples (B j : ℕ) :
    ∃ S : Finset ℕ, S.card = j ∧ (∀ K ∈ S, B ≤ K ∧ 1 < K) ∧ GoodAverage S := by
  induction j with
  | zero =>
    exact ⟨∅,rfl,by simp,Eventually.of_forall fun X => by simp [mean,deviation]⟩
  | succ j ih =>
    obtain ⟨S,hc,hs,hg⟩ := ih
    have ht := eventually_all.mpr (fun K : S =>
      cross_eventually K.val (by positivity : 0 < 1/(2*((S.card:ℝ)+1))))
    obtain ⟨L,h,h₁,hB,hL⟩ := (ht.and ((eventually_gt_atTop 1).and
      ((eventually_ge_atTop B).and (eventually_gt_atTop (S.sup id))))).exists
    have hn : L ∉ S := fun hl => hL.not_ge (le_sup (f := id) hl)
    refine ⟨insert L S,by rw [card_insert_of_notMem hn,hc],?_,variance_step hg h₁ hn
      (eventually_all.mpr h)⟩
    intro K hk
    rcases mem_insert.mp hk with rfl|hm
    · exact ⟨hB,h₁⟩
    exact hs K hm

def sampled (K N : ℕ) (u : ℕ → ℂ) := part N N (fun n => (sample K n:ℂ)*u n)

/-- The bound is simultaneous over all twice-disk-bounded tests. -/
theorem sample_test {S : Finset ℕ} (hs : GoodAverage S)
    (hk : ∀ K ∈ S, 1 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℂ, (∀ n, 0 < n → ‖u n‖ ≤ 2) →
      (S.card:ℝ)/18 * ‖part N N u‖ ≤ Real.sqrt (8*S.card) + ∑ K ∈ S, ‖sampled K N u‖ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,eventually_gt_atTop 0] with N hN hn
  intro u hu
  have he : (S.card:ℝ)/18 ≤ ∑ K ∈ S, rate K := by
    simpa only [sum_const,nsmul_eq_mul,mul_one_div] using
      sum_le_sum (s := S) (fun K hK => rate_lower (hk K hK))
  have ht : (∑ K ∈ S, sampled K N u) - ((∑ K ∈ S, rate K):ℝ) * part N N u =
      part N N (fun n => (deviation S n:ℂ)*u n) := by
    unfold sampled
    rw [part_sum,part_mul,part_sub]
    have hh (n : ℕ) : ∑ K ∈ S, (sample K n:ℂ) * u n =
        (deviation S n:ℂ)*u n + (↑(∑ K ∈ S, rate K) : ℂ)*u n := by
      simp only [deviation,center,sum_sub_distrib,Complex.ofReal_sub,Complex.ofReal_sum,← sum_mul]
      ring
    simp only [hh,add_sub_cancel_right]
  have hv : ‖part N N (fun n => (deviation S n:ℂ)*u n)‖ ≤ Real.sqrt (8*S.card) := by
    apply Real.le_sqrt_of_sq_le
    refine (part_cauchy hn le_rfl _).trans ?_
    have hh (n : ℕ) (hm : n ∈ Icc 1 N) :
        ‖(deviation S n:ℂ)*u n‖^2 ≤ 4 * (deviation S n)^2 := by
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) (hu n (mem_Icc.mp hm).1) 2).trans_eq (by norm_num))
        (sq_nonneg _)
    refine (div_le_div_of_nonneg_right (sum_le_sum hh) (by positivity : 0 ≤ (N:ℝ))).trans ?_
    rw [← mul_sum,mul_div_assoc]
    rw [mean,interval,Nat.floor_natCast] at hN
    linarith
  have hp : (0:ℝ) ≤ ∑ K ∈ S, rate K := le_trans (by positivity) he
  have h := norm_sub_le (∑ K ∈ S, sampled K N u) (part N N (fun n => (deviation S n:ℂ)*u n))
  rw [← ht,sub_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp] at h
  rw [← ht] at hv
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (h.trans ((add_le_add (norm_sum_le _ _) hv).trans_eq (add_comm _ _)))

end Sampling

end Pythagorean.Cube.FH
