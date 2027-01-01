import Pythagorean.FHDivisors

/-!
# Removing the prime square exceptions to multiplicativity
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Faces.SieveBox

variable {M N p : ℕ} {f g : ℕ → ℂ} {δ : ℝ}

def Bounded (g : ℕ → ℂ) := ∀ n, 0 < n → ‖g n‖ ≤ 1

theorem Bounded.mul (hf : Bounded f) (hg : Bounded g) : Bounded (fun n => f n * g n) := by
  intro n hn
  rw [norm_mul]
  exact mul_le_one₀ (hf n hn) (norm_nonneg _) (hg n hn)

theorem Multiplicative.bound (hf : Multiplicative f) : Bounded f := hf.disk

theorem div_length (hN : N ≤ M) (hp : 0 < p) :
    ((N/p:ℕ):ℝ) ≤ (M:ℝ)*(1/(p:ℝ)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast (Nat.div_mul_le_self N p).trans hN

theorem multiplication_error (hM : 0 < M) (hN : N ≤ M)
    (hp : Nat.Prime p) (hδ : 2/(p:ℝ) ≤ δ) (hf : Multiplicative f) (hg : Bounded g) :
    ‖part M (N/p) (fun n => f (p*n)*g (p*n)) -
      part M (N/p) (fun n => f n*(f p*g (p*n)))‖ ≤ δ*(1/(p:ℝ)) := by
  rw [part_sub,part,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity : (0:ℝ) < M)]
  apply (norm_sum_le _ _).trans
  have hi : Function.Injective (p * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  calc
    _ ≤ ∑ n ∈ Icc 1 (N/p), if p ∣ n then (2:ℝ) else 0 := by
      refine sum_le_sum fun n hn => ?_
      have hn' : 0 < n := (mem_Icc.mp hn).1
      split
      · have ha := (hf.bound.mul hg) _ (Nat.mul_pos hp.pos hn')
        have hb : ‖f n * (f p * g (p*n))‖ ≤ 1 := by
          simp only [norm_mul]
          exact mul_le_one₀ (hf.disk n hn') (by positivity)
            (mul_le_one₀ (hf.disk p hp.pos) (norm_nonneg _) (hg _ (Nat.mul_pos hp.pos hn')))
        exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by norm_num))
      · rename_i h
        rw [hf.mul p n hp.pos hn' (hp.coprime_iff_not_dvd.mpr h),mul_comm (f p),mul_assoc,
          sub_self,norm_zero]
    _ = ((N/p/p:ℕ):ℝ) * 2 := by
      rw [← sum_filter,divisor_set _ hp.pos,sum_const,card_image_of_injective _ hi]
      simp [Nat.card_Icc,nsmul_eq_mul]
    _ ≤ ((M:ℝ)*(1/p))*(1/p)*2 :=
      mul_le_mul_of_nonneg_right ((div_length (le_refl (N/p)) hp.pos).trans
        (mul_le_mul_of_nonneg_right (div_length hN hp.pos) (by positivity))) (by norm_num)
    _ = (2/(p:ℝ))*(1/p)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (by positivity)) (by positivity)

def term (N : ℕ) (f g : ℕ → ℂ) (p n : ℕ) : ℂ :=
  if n ≤ N/p then f p*g (p*n) else 0

theorem truncate (h : N ≤ M) (g : ℕ → ℂ) :
    part M M (fun n => if n ≤ N then g n else 0) = part M N g := by
  have he : (Icc 1 M).filter (· ≤ N) = Icc 1 N := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [part,part,← sum_filter,he]

theorem prime_replacement (hM : 0 < M) (hN : N ≤ M) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p ∧ 2/(p:ℝ) ≤ δ) (hf : Multiplicative f) (hg : Bounded g) :
    ‖(∑ p ∈ s, part M (N/p) (fun n => f (p*n)*g (p*n))) -
      part M M (fun n => f n * ∑ p ∈ s, term N f g p n)‖ ≤ δ*mass s := by
  have he : part M M (fun n => f n * ∑ p ∈ s, term N f g p n) =
      ∑ p ∈ s, part M (N/p) (fun n => f n*(f p*g (p*n))) := by
    simp only [mul_sum]
    rw [← part_sum M M s (fun p n => f n * term N f g p n)]
    refine sum_congr rfl fun p _ => ?_
    simp only [term,mul_ite,mul_zero]
    exact truncate ((Nat.div_le_self _ _).trans hN) _
  rw [he,← sum_sub_distrib,mass,mul_sum]
  exact (norm_sum_le _ _).trans (sum_le_sum fun p hp =>
    multiplication_error hM hN (hs p hp).1 (hs p hp).2 hf hg)

end Pythagorean.Cube.FH
