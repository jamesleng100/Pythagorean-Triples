import Pythagorean.HKInverse

/-!
# Moment inequalities and the bottom factor
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {X : Type} [AddCommGroup X] [Fintype X]

theorem diff_mean (f : X → ℂ) :
    cmean (fun h => cmean (diff h f)) = (‖cmean f‖^2 : ℝ) := by
  unfold diff
  rw [exchange]
  have h (x : X) : cmean (fun y => f (x+y)) = cmean f := by
    simpa only [add_comm _ x] using translate f x
  simp only [mean_mul_right,h,Sieve.mean_mul,mean_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem moment_nn (d : ℕ) (f : X → ℂ) : 0 ≤ moment d f := by
  induction d generalizing f with
  | zero => exact sq_nonneg _
  | succ n ih => exact avg_nonneg fun _ => ih _

theorem moment_bound (d : ℕ) {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : moment d f ≤ 1 := by
  induction d generalizing f with
  | zero =>
    rw [moment]
    exact pow_le_one₀ (norm_nonneg _) (Sieve.mean_bound hf)
  | succ n ih =>
    refine avg_le fun h => ih (f := diff h f) fun x => ?_
    rw [diff,norm_mul,RCLike.norm_conj]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hf _)

theorem moment_next (d : ℕ) (f : X → ℂ) : moment d f ^ 2 ≤ moment (d+1) f := by
  induction d generalizing f with
  | zero =>
    have he := (norm_mean_sq (fun h => cmean (diff h f)))
    rw [diff_mean,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at he
    simpa only [moment] using he
  | succ n ih =>
    change (avg fun h => moment n (diff h f))^2 ≤ avg fun h => moment (n+1) (diff h f)
    exact (avg_sq _).trans (avg_mono fun h => ih _)

variable {f : S.Arr} {d : ℕ}

theorem Null.prev (h : Null (d+1) f) : Null d f := by
  have he : Tendsto (fun i => (moment d (f i))^2) S.U (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun _ => moment_next _ _) h
  simpa only [Null,Real.sqrt_zero,Real.sqrt_sq (moment_nn _ _)] using he.sqrt

theorem null_iff : Null 0 f ↔ Silent f := by
  simp only [Null,Silent,moment]
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  intro h
  simpa only [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using h.norm.pow 2

theorem Null.mean (h : Null d f) : Silent f := by
  induction d with
  | zero => exact null_iff.mp h
  | succ d ih => exact ih h.prev

theorem Lower.next {p : S.Ph} (h : Lower d p) : Lower (d+1) p :=
  fun f hf hn => h f hf hn.prev

end Pythagorean.Cube.Scale

