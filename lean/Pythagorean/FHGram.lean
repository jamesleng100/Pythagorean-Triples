import Pythagorean.FHReplace

/-!
# The finite Kátai Gram matrix
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {M N p q : ℕ} {f g : ℕ → ℂ}

def pair (M N : ℕ) (g : ℕ → ℂ) (p q : ℕ) :=
  part M (N/q) (fun n => g (p*n) * conj (g (q*n)))

def gram (M N : ℕ) (f g : ℕ → ℂ) (p q : ℕ) :=
  part M M (fun n => term N f g p n * conj (term N f g q n))

theorem gram_symm (M N : ℕ) (f g : ℕ → ℂ) (p q : ℕ) :
    gram M N f g p q = conj (gram M N f g q p) := by
  simp only [gram,part,map_div₀,map_natCast,map_sum,map_mul,starRingEnd_self_apply]
  simp only [mul_comm]

theorem gram_bound (hN : N ≤ M) (hp : 0 < p) (hq : p ≤ q) (hf : Bounded f) (g : ℕ → ℂ) :
    ‖gram M N f g p q‖ ≤ ‖pair M N g p q‖ := by
  have he : gram M N f g p q = (f p * conj (f q)) * pair M N g p q := by
    rw [gram,pair,part_mul,← truncate ((Nat.div_le_self N q).trans hN)]
    congr 1
    funext n
    by_cases h : n ≤ N/q
    · have hn := h.trans (Nat.div_le_div_left hq hp)
      rw [term,term,if_pos h,if_pos hn,if_pos h,map_mul]
      ring
    simp only [term,if_neg h,map_zero,mul_zero]
  rw [he,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (hf p hp) (norm_nonneg _) (hf q (hp.trans_le hq))

theorem gram_diagonal (hM : 0 < M) (hN : N ≤ M) (hp : 0 < p) (hf : Bounded f)
    (hg : Bounded g) : ‖gram M N f g p p‖ ≤ 1/(p:ℝ) := by
  apply (gram_bound hN hp le_rfl hf _).trans
  rw [pair,part,norm_div,Complex.norm_natCast,div_le_iff₀' (by positivity : (0:ℝ) < M)]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (div_length hN hp)
  calc
    _ ≤ ∑ _ ∈ Icc 1 (N/p), (1:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have h := hg _ (Nat.mul_pos hp (mem_Icc.mp hn).1)
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_one₀ h (norm_nonneg _) h
    _ = _ := by simp [Nat.card_Icc]

theorem gram_energy (M N : ℕ) (f g : ℕ → ℂ) (s : Finset ℕ) :
    (∑ n ∈ Icc 1 M, ‖∑ p ∈ s, term N f g p n‖^2)/(M:ℝ) =
      ∑ p ∈ s, ∑ q ∈ s, (gram M N f g p q).re := by
  let u (p n : ℕ) := term N f g p n
  have he (n) : ‖∑ p ∈ s, u p n‖^2 =
      ∑ p ∈ s, ∑ q ∈ s, (u p n * conj (u q n)).re := by
    rw [← Gaussian.cross_self,Gaussian.cross,map_sum,sum_mul,Complex.re_sum]
    simp only [mul_sum,Complex.re_sum]
  change (∑ n ∈ Icc 1 M, ‖∑ p ∈ s, u p n‖^2)/(M:ℝ) = _
  simp only [he,gram,part,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm,sum_div]

theorem part_gram (hM : 0 < M) (N : ℕ) (hf : Bounded f) (g : ℕ → ℂ) (s : Finset ℕ) :
    ‖part M M (fun n => f n * ∑ p ∈ s, term N f g p n)‖^2 ≤
      ∑ p ∈ s, ∑ q ∈ s, ‖gram M N f g p q‖ := by
  apply (part_cauchy hM le_rfl _).trans
  refine le_trans ?_ ((gram_energy M N f g s).trans_le
    (sum_le_sum fun p _ => sum_le_sum fun q _ => Complex.re_le_norm _))
  refine div_le_div_of_nonneg_right (sum_le_sum fun n hn => ?_) (by positivity)
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (hf _ (mem_Icc.mp hn).1)) 2

end Pythagorean.Cube.FH
