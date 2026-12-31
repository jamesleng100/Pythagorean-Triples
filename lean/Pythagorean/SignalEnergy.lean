import Pythagorean.SignalLimit

/-!
# A scalar Bessel bound for an arbitrary bounded triangular array
-/

noncomputable section

namespace Pythagorean.Signal

open Filter PrimeScale Finset
open scoped Topology

theorem scalar_energy {X : ℝ} (hx : 0 < X) (s : Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (c : ℕ → ℝ) :
    2 * (∑ p ∈ s, c p * mean X (fun n => centered p n * f n)) ≤
      mean X (fun _ => 1) + ∑ p ∈ s, ∑ q ∈ s,
        (c p * c q) * mean X (fun n => centered p n * centered q n) := by
  have h := mean_mono hx (f := fun n =>
      2 * (∑ p ∈ s, c p * (centered p n * f n)))
    (g := fun n => 1 + ∑ p ∈ s, ∑ q ∈ s,
      (c p * c q) * (centered p n * centered q n)) (fun n _ => by
        let b := ∑ p ∈ s, c p * centered p n
        have h₁ : (∑ p ∈ s, c p * (centered p n * f n)) = b * f n := by
          simp only [b,sum_mul,mul_assoc]
        have h₂ : (∑ p ∈ s, ∑ q ∈ s,
            (c p * c q) * (centered p n * centered q n)) = b^2 := by
          rw [sq]
          unfold b
          rw [sum_mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
            mul_mul_mul_comm _ _ _ _
        rw [h₁,h₂]
        have hs := pow_le_pow_left₀ (abs_nonneg _) (hf n) 2
        rw [sq_abs,one_pow] at hs
        nlinarith [sq_nonneg (b - f n)])
  simpa only [mean_add,mean_mul,mean_sum] using h

theorem scalar_bessel {ι : Type} {l : Filter ι} [l.NeBot] {X : ι → ℝ}
    (hx : ∀ i, 0 < X i) (ht : Tendsto X l atTop) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (f : ι → ℕ → ℝ) (hf : ∀ i n, |f i n| ≤ 1)
    (c : ℕ → ℝ) (hc : ∀ p ∈ s, Tendsto
      (fun i => mean (X i) (fun n => centered p n * f i n)) l (𝓝 (1/(p:ℝ)*c p))) :
    ∑ p ∈ s, (c p)^2 * (1/(p:ℝ)) ≤ 1 := by
  have hl := (tendsto_finsetSum s (fun p hp => (hc p hp).const_mul (c p))).const_mul 2
  have hr := (one_limit.comp ht).add (tendsto_finsetSum s fun p hp =>
    tendsto_finsetSum s fun q hq =>
      ((centered_limit (hs p hp) (hs q hq)).comp ht).const_mul (c p * c q))
  have hh := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun i =>
    scalar_energy (hx i) s (f i) (hf i) c)
  have hu (p) (hp : p ∈ s) :
      (∑ q ∈ s, c p * c q * (if p = q then variance p else 0)) ≤
        c p * (1/(p:ℝ) * c p) := by
    rw [sum_eq_single_of_mem p hp (fun q _ h => by rw [if_neg (Ne.symm h),mul_zero]),
      if_pos rfl]
    unfold variance
    nlinarith [sq_nonneg (c p * (1/(p:ℝ)))]
  have he (p : ℕ) : c p * (1/(p:ℝ) * c p) = (c p)^2 * (1/(p:ℝ)) := by ring
  have hu' := sum_le_sum hu
  simp only [he] at hu' hh
  linarith

end Pythagorean.Signal

