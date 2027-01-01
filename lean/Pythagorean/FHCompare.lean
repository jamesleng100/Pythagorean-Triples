import Pythagorean.FHRestrict

/-!
# Comparison of Gowers uniformity on comparable cycles
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {N M H : ℕ} [NeZero N] [NeZero M]

theorem trim_frequency (h : H ≤ N) (f : ZMod M → ℂ) (a : ZMod N) :
    ‖Fejer.fourier (trim N H f) a‖ * N = ‖roll H f a 0‖ * M := by
  have he : Fejer.fourier (trim N H f) a = part N H (fun n => f n * Fejer.wave a n) :=
    cut_sum h (fun n => f n) (Fejer.wave a)
  rw [he,roll,part,part,norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℝ) ≠ 0),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M) : (M:ℝ) ≠ 0)]
  simp only [zero_add,mul_comm]

def Comparison (d : ℕ) (ε : ℝ) :=
  ∃ L : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N M : ℕ, ∀ [NeZero N] [NeZero M],
    L ≤ N → N ≤ M → M ≤ 2*N → ∀ H : ℕ, H ≤ N → ∀ f : ZMod M → ℂ,
    (∀ x, ‖f x‖ ≤ 1) → moment d (trim N H f) ≤ ε + C * moment d f

theorem first_comparison {ε : ℝ} (he : 0 < ε) : Comparison 1 ε := by
  let δ := min 1 (ε/2)
  have hd : 0 < δ := lt_min one_pos (half_pos he)
  obtain ⟨L,hL⟩ := exists_nat_gt (8/δ)
  let c := (δ/8 * (δ/2)^2)^2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨L,c⁻¹,inv_pos.mpr hc,?_⟩
  intro N M hN hM hl hn hm H hh f hf
  have hb : ∀ x, ‖trim N H f x‖ ≤ 1 := trim_disk hf
  by_cases h : moment 1 (trim N H f) ≤ ε
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hc).le (Scale.moment_nn _ _)))
  obtain ⟨a,ha⟩ := Fejer.large_frequency hb
  have hx : ‖Fejer.fourier (trim N H f) a‖ ≤ 1 := by
    refine Sieve.mean_bound fun x => ?_
    rw [norm_mul,Fejer.wave_norm,mul_one]
    exact hb _
  have h₁ : ε ≤ ‖Fejer.fourier (trim N H f) a‖ := by
    exact (not_le.mp h).le.trans (ha.trans (by nlinarith [norm_nonneg (Fejer.fourier (trim N H f) a)]))
  have h₂ : δ ≤ ‖roll H f a 0‖ := by
    have ht := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) N)
    rw [trim_frequency hh] at ht
    have h₃ := ht.trans (mul_le_mul_of_nonneg_left (show (M:ℝ) ≤ 2*N by exact_mod_cast hm)
      (norm_nonneg _))
    apply le_trans (min_le_right 1 (ε/2))
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (NeZero.pos N) : (0:ℝ) < N)
    linarith
  have h₃ : 8/δ ≤ (M:ℝ) := hL.le.trans (Nat.cast_le.mpr (hl.trans hn))
  have h₄ : c ≤ moment 1 f := roll_inverse (hh.trans hn) hf a hd (min_le_left _ _) h₃ h₂
  exact (Scale.moment_bound 1 hb).trans ((show 1 ≤ c⁻¹ * moment 1 f by rw [← div_eq_inv_mul,one_le_div hc]; exact h₄).trans
    (le_add_of_nonneg_left he.le))

theorem comparison (d : ℕ) {ε : ℝ} (he : 0 < ε) : Comparison (d+1) ε := by
  induction d generalizing ε with
  | zero => exact first_comparison he
  | succ d ih =>
    let k := (factor (d+1))^2
    have hk : 0 < k := pow_pos (factor_pos _) _
    let δ := ε/(3*k)
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨L,C,hc,ht⟩ := ih hd
    refine ⟨L,k*6*C,by positivity,?_⟩
    intro N M hN hM hl hn hm H hh f hf
    let m (t : ZMod M) := moment (d+1) (diff t f)
    have hu (H' : ℕ) (hH : H' ≤ N) (t : ZMod M) :
        moment (d+1) (trim N H' (diff t f)) ≤ δ + C*m t := by
      refine ht N M hl hn hm H' hH _ fun x => ?_
      rw [diff,norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)
    have hx (t : ZMod N) : moment (d+1) (diff t (trim N H f)) ≤ k *
        (δ+C*m (lift M t) + (δ+C*m (lift M t - (N:ZMod M))) + (δ+C*m (lift M t - (N:ZMod M)))) := by
      rw [trim_diff hh]
      exact (three_terms _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (hu _ ((Nat.sub_le H _).trans hh) _) (hu H hh _))
          (hu _ ((min_le_left _ _).trans hh) _)) hk.le)
    change avg (fun t => moment (d+1) (diff t (trim N H f))) ≤ _
    apply (avg_mono hx).trans
    simp only [avg_mul,avg_add,avg_const]
    have ha (b : ZMod M) := lift_avg hn hm b m (fun _ => Scale.moment_nn _ _)
    have hb := ha 0
    simp only [sub_zero] at hb
    have heq : k*(δ+δ+δ) = ε := by unfold δ; field_simp; ring
    change _ ≤ ε + k*6*C * avg m
    have h₁ := mul_le_mul_of_nonneg_left hb (mul_pos hk hc).le
    have h₂ := mul_le_mul_of_nonneg_left (ha (N:ZMod M)) (mul_pos hk hc).le
    linarith only [h₁,h₂,heq]

end Pythagorean.Cube.FH

