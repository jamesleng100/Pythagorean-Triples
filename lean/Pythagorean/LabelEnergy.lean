import Pythagorean.DivisibilityMean

/-!
# Bessel's inequality with different labels for the different primes
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Finset Concentration

variable {G : Type}

theorem label_energy (s : Finset ℕ) (g : ℕ → G) (a : G) (w : ℕ → ℝ) :
    2 * (∑ p ∈ s, w p * flag (a = g p)) ≤ 1 +
      ∑ p ∈ s, ∑ q ∈ s, (w p * w q) * flag (g p = g q) := by
  classical
  let V := fun u => ∑ p ∈ s, w p * flag (u = g p)
  let t := insert a (s.image g)
  have hh : 2 * V a ≤ 1 + ∑ u ∈ t, (V u)^2 := by
    have h := single_le_sum (s := t) (f := fun u => (V u)^2)
      (fun _ _ => sq_nonneg _) (mem_insert_self a _)
    nlinarith [sq_nonneg (V a - 1)]
  refine hh.trans (le_of_eq (congrArg (1 + ·) ?_))
  have he (u : G) : (V u)^2 = ∑ p ∈ s, ∑ q ∈ s,
      (w p * w q) * (flag (u = g p) * flag (u = g q)) := by
    unfold V
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single_of_mem (g p) (mem_insert_of_mem (mem_image_of_mem g hp))]
  · simp only [flag,if_true,one_mul]
  intro u _ hu
  simp [flag,hu]

theorem energy_mean {X : ℝ} (hx : 0 < X) (s : Finset ℕ) (g : ℕ → G)
    (a : ℕ → G) (c : ℕ → ℝ) :
    2 * (∑ p ∈ s, c p * mean X (fun n => centered p n * flag (a n = g p))) ≤
      mean X (fun _ => 1) + ∑ p ∈ s, ∑ q ∈ s,
        (c p * c q * flag (g p = g q)) * mean X (fun n => centered p n * centered q n) := by
  have h := mean_mono hx (f := fun n =>
      2 * (∑ p ∈ s, c p * (centered p n * flag (a n = g p))))
    (g := fun n => 1 + ∑ p ∈ s, ∑ q ∈ s,
      (c p * c q * flag (g p = g q)) * (centered p n * centered q n)) (fun n _ => by
        have hv := label_energy s g (a n) (fun p => c p * centered p n)
        simp only [mul_assoc] at hv ⊢
        simpa only [mul_comm,mul_assoc,mul_left_comm] using hv)
  simpa only [mean_add,mean_mul,mean_sum] using h

end Pythagorean.PrimeScale

