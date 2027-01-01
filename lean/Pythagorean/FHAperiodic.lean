import Pythagorean.FHResidueInverse

/-!
# The normalized interval norm and Frantzikinakis–Host Theorem 2.5
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {s N : ℕ} {f : ℕ → ℂ}

/-- The interval norm of §2.1, using the admissible ambient length 2N+1.
The numerator and denominator use the same cyclic group. -/
def intervalNorm (s N : ℕ) (f : ℕ → ℂ) :=
  gowers s (cut N (2*N+1) f) / gowers s (cut N (2*N+1) (fun _ => 1))

theorem mean_power {G : Type} [AddCommGroup G] [Fintype G] (d : ℕ) (u : G → ℂ) :
    ‖cmean u‖^(2^(d+1)) ≤ moment d u := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [pow_succ (2:ℕ) (d+1),pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (Scale.moment_next d u)

theorem mean_le_gowers {G : Type} [AddCommGroup G] [Fintype G] (hs : 0 < s)
    (u : G → ℂ) : ‖cmean u‖ ≤ gowers s u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hn : 0 ≤ gowers (d+1) u := Real.rpow_nonneg (Scale.moment_nn _ _) _
  by_contra! h
  have he := pow_lt_pow_left₀ h hn (by positivity : (2:ℕ)^(d+1) ≠ 0)
  rw [gowers_pow,Nat.add_sub_cancel] at he
  exact he.not_ge (mean_power d u)

theorem interval_mask (hs : 0 < s) (hn : 0 < N) :
    (1:ℝ)/3 ≤ gowers s (cut N (2*N+1) (fun _ => 1)) := by
  refine le_trans ?_ (mean_le_gowers hs _)
  have ht : cmean (cut N (2*N+1) (fun _ => 1)) = (N:ℂ)/(2*N+1:ℕ) := by
    have h := cut_sum (by omega : N ≤ 2*N+1) (fun _ => 1) (fun _ => 1)
    simpa only [show (fun _ : ZMod (2*N+1) => (1:ℂ)) = 1 from rfl,
      mul_one,one_mul,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using h
  rw [ht,norm_div,Complex.norm_natCast,Complex.norm_natCast,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  have hp : (1:ℝ) ≤ N := by exact_mod_cast hn
  push_cast
  linarith

/-- A fixed common difference detects every large interval norm. The entire
progression is contained in [1,N] and the sum is large relative to N. -/
theorem interval_inverse (hi : Scale.Inverse) (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) :
    ∃ q L : ℕ, 0 < q ∧ 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, L ≤ N →
      ∀ f, Multiplicative f → ε ≤ intervalNorm s N f →
        ∃ b ∈ Icc 1 q, ∃ X : ℕ, q*X+b ≤ N ∧ δ*N < ‖∑ n ∈ Icc 1 X, f (q*n+b)‖ := by
  obtain ⟨q,L,hq,δ,hd,h⟩ := progression_inverse hi hs (by positivity : 0 < ε*(1/3))
  refine ⟨q,L+1,hq,Nat.succ_pos _,δ,hd,?_⟩
  intro N hn f hf hu
  have hm := interval_mask (by omega : 0 < s) (by omega : 0 < N)
  rw [intervalNorm,le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hm)] at hu
  exact h N (2*N+1) (by omega) (by omega) f hf ((mul_le_mul_of_nonneg_left hm he.le).trans hu)

theorem Aperiodic.uniform (ha : Aperiodic f) (hf : Multiplicative f)
    (ho : AtOrder (s-1)) (hs : 2 ≤ s) :
    Tendsto (fun N => intervalNorm s N f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨q,L,hq,δ,hd,h⟩ := small_cut ho hs (by positivity : 0 < ε/4)
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop 0,ha.small hq hd] with N hl hn ht
  have hm := interval_mask (by omega : 0 < s) hn
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) hm
  have hu := h N (2*N+1) hl (by omega) f hf ht
  have hnn : 0 ≤ gowers s (cut N (2*N+1) f) := Real.rpow_nonneg (Scale.moment_nn _ _) _
  rw [dist_zero_right,Real.norm_eq_abs,intervalNorm,abs_of_nonneg (div_nonneg hnn hp.le),
    div_lt_iff₀ hp]
  exact hu.trans_lt (by linarith only [mul_le_mul_of_nonneg_left hm he.le,he])

theorem theorem_2_5 (hi : Scale.Inverse) (hs : 2 ≤ s) (hf : Multiplicative f)
    (ha : Aperiodic f) : Tendsto (fun N => intervalNorm s N f) atTop (𝓝 0) :=
  ha.uniform hf (of_inverse hi _) hs

theorem theorem_2_5_two (hf : Multiplicative f) (ha : Aperiodic f) :
    Tendsto (fun N => intervalNorm 2 N f) atTop (𝓝 0) :=
  ha.uniform hf order_two le_rfl

end Pythagorean.Cube.FH
