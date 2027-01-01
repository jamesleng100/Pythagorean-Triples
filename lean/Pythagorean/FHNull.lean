import Pythagorean.FHWindow

/-!
# Every fixed Gowers norm of the remainder tends to zero
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Scale Fejer

theorem moment_mul {X : Type} [AddCommGroup X] [Fintype X] (d : ℕ) (c : ℂ) (f : X → ℂ) :
    moment d (fun t => c * f t) = ‖c‖^(2^(d+1)) * moment d f := by
  induction d generalizing c f with
  | zero => rw [moment,moment,Sieve.mean_mul,norm_mul,mul_pow]; rfl
  | succ d ih =>
    have he (h : X) : diff h (fun t => c * f t) = fun t => (c*conj c) * diff h f t := by
      funext t
      simp only [diff,map_mul]
      ring
    rw [moment,moment]
    simp_rw [he,ih]
    rw [avg_mul,norm_mul,RCLike.norm_conj,← sq,← pow_mul,← pow_succ']

variable {S : Scale}

theorem remove_half (d : ℕ) (u : S.Arr) (hu : Null d (half u)) : Null d u := by
  have he (i : ℕ) : moment d (u i) = ‖(2:ℂ)‖^(2^(d+1))*moment d (half u i) := by
    rw [← moment_mul]
    have hh : (fun x => (2:ℂ) * half u i x) = u i := by
      funext x
      rw [half,mul_inv_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
    rw [hh]
  simp only [Null,he]
  unfold Null at hu
  simpa only [mul_zero] using hu.const_mul (‖(2:ℂ)‖^(2^(d+1)))

theorem lift_half {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ} {K : S.Arr}
    (hi : Inverse) (hk : Probability K) (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i)) (h₂ : Null 1 (half (segment S N f - filtered K (segment S N f)))) (d : ℕ) :
    Null (d+1) (half (segment S N f - filtered K (segment S N f))) := by
  let u := segment S N f
  let v := half (u - filtered K u)
  have hd : Disk v := half_disk hk (fun i => cut_bound (hf i).disk)
  induction d with
  | zero => exact h₂
  | succ d ih =>
    by_contra hn
    obtain ⟨p,hp,hs⟩ := hi S (d+1) (Nat.succ_pos _) v hd ih hn
    have hl : ¬ Lower (d+1) p := fun h => hs (h v hd ih)
    exact hs (half_silent (higher_orthogonal hi hp hl hN hf)
      (filtered_silent hk (shift_orthogonal hi hp hl hN hf)))

namespace Window

variable (A : Window S) {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ}

theorem null_one (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i)) :
    Null 1 (half (segment S N f - filtered A.K (segment S N f))) := by
  let u := segment S N f
  let v := half (u - filtered A.K u)
  have hd : Disk v := half_disk A.probability (fun i => cut_bound (hf i).disk)
  by_contra hn
  obtain ⟨a,ha⟩ := base_frequency hd hn
  exact ha (A.response hN hf a)

theorem null_half (hi : Inverse) (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i)) (d : ℕ) :
    Null (d+1) (half (segment S N f - filtered A.K (segment S N f))) := by
  exact lift_half hi A.probability hN hf (A.null_one hN hf) d

theorem uniform_two (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i)) :
    Tendsto (fun i => moment 1 (cut (N i) (S.M i) (f i) -
      smooth (N i) (A.K i) (f i))) S.U (𝓝 0) := by
  have hn := remove_half _ _ (A.null_one hN hf)
  simpa only [Null,segment,filtered,Pi.sub_apply,conv_cut (hN _)] using hn

theorem uniform (hi : Inverse) (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i)) (d : ℕ) :
    Tendsto (fun i => moment d (cut (N i) (S.M i) (f i) -
      smooth (N i) (A.K i) (f i))) S.U (𝓝 0) := by
  have hn := (remove_half _ _ (A.null_half hi hN hf d)).prev
  simpa only [Null,segment,filtered,Pi.sub_apply,conv_cut (hN _)] using hn

end Window

end Pythagorean.Cube.FH

