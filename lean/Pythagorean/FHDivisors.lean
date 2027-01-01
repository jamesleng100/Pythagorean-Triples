import Pythagorean.FHPrefix
import Pythagorean.ResidueMass
import Pythagorean.TotalEnergy

/-!
# Divisor sampling with an ambient denominator
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Faces.SieveBox

variable {M N p : ℕ} {s : Finset ℕ}

def part (M N : ℕ) (g : ℕ → ℂ) := (∑ n ∈ Icc 1 N, g n)/(M:ℂ)

theorem part_sub (M N : ℕ) (f g : ℕ → ℂ) :
    part M N f - part M N g = part M N (fun n => f n - g n) := by
  rw [part,part,part,sum_sub_distrib,sub_div]

theorem part_mul (M N : ℕ) (a : ℂ) (f : ℕ → ℂ) :
    a * part M N f = part M N (fun n => a * f n) := by
  rw [part,part,← mul_sum,mul_div_assoc]

theorem part_sum (M N : ℕ) (s : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ s, part M N (f p)) = part M N (fun n => ∑ p ∈ s, f p n) := by
  simp only [part]
  rw [← sum_div,sum_comm]

theorem part_cauchy (hM : 0 < M) (h : N ≤ M) (f : ℕ → ℂ) :
    ‖part M N f‖^2 ≤ (∑ n ∈ Icc 1 N, ‖f n‖^2)/(M:ℝ) := by
  have hm : 0 < (M:ℝ) := by positivity
  rw [part,norm_div,Complex.norm_natCast,div_pow,div_le_div_iff₀ (by positivity) hm]
  have he : ((Icc 1 N).card:ℝ) ≤ M := by simpa [Nat.card_Icc] using h
  have hc := (Gaussian.cauchy_norm (Icc 1 N) f).trans
    (mul_le_mul_of_nonneg_right he (sum_nonneg fun n _ => sq_nonneg ‖f n‖))
  exact (mul_le_mul_of_nonneg_right hc hm.le).trans_eq (by ring)

theorem divisor_set (N : ℕ) (hp : 0 < p) :
    (Icc 1 N).filter (p ∣ ·) = (Icc 1 (N/p)).image (p * ·) := by
  ext n
  simp only [mem_filter,mem_image,mem_Icc]
  constructor
  · rintro ⟨⟨hn,hN⟩,j,rfl⟩
    refine ⟨j,⟨Nat.pos_of_ne_zero fun h => by simp [h] at hn,?_⟩,rfl⟩
    rw [Nat.le_div_iff_mul_le hp,mul_comm]
    exact hN
  rintro ⟨j,⟨hj,hN⟩,rfl⟩
  rw [Nat.le_div_iff_mul_le hp,mul_comm] at hN
  exact ⟨⟨Nat.mul_pos hp hj,hN⟩,dvd_mul_right _ _⟩

theorem divisor_identity (M N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (g : ℕ → ℂ) :
    (∑ p ∈ s, part M (N/p) (fun n => g (p*n))) =
    part M N (fun n => (Faces.SieveBox.count s n : ℂ) * g n) := by
  let F (p n : ℕ) := (flag (p ∣ n) : ℂ) * g n
  have e (p : ℕ) (hp : p ∈ s) : part M (N/p) (fun n => g (p*n)) = part M N (F p) := by
    have hi : Function.Injective (p * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left (hs p hp).pos he
    simp only [part,F,flag,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
      ite_mul,one_mul,zero_mul,← sum_filter,divisor_set N (hs p hp).pos,sum_image hi.injOn]
  rw [sum_congr rfl e,part_sum]
  simp only [F,Faces.SieveBox.count,Complex.ofReal_sum,sum_mul]

theorem divisor_error (hM : 0 < M) (hN : N ≤ M) (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : (∑ n ∈ Icc 1 M, cost s n) ≤ 2 * mass s * M)
    {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) :
    ‖(mass s:ℂ) * part M N g - ∑ p ∈ s, part M (N/p) (fun n => g (p*n))‖^2 ≤
      2 * mass s := by
  rw [divisor_identity M N hs,part_mul,part_sub]
  apply (part_cauchy hM hN _).trans
  rw [div_le_iff₀ (by positivity : (0:ℝ) < M)]
  refine le_trans ?_ hc
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hN)
    (fun n _ _ => sq_nonneg (Faces.SieveBox.count s n - mass s)))
  refine sum_le_sum fun n hn => ?_
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,sq_sub_comm]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (hg n (mem_Icc.mp hn).1))

end Pythagorean.Cube.FH
