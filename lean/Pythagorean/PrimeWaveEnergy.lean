import Pythagorean.PrimeWave
import Pythagorean.BoxEnergy

/-!
# Exact mean square of convolution with a prime-field character
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Gaussian Finset Concentration
open scoped Classical ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} {R : ℝ}

def raw (χ : MulChar (ZMod p) ℂ) (K : ZMod p → ℂ) (x : ZMod p) :=
  ∑ a, χ (x-a) * K a

theorem cross_terms (hχ : χ ≠ 1) (K : ZMod p → ℂ) (a b : ZMod p) :
    (∑ x, cross (χ (x-a)*K a) (χ (x-b)*K b)) =
      (if a = b then (p:ℝ) * ‖K a‖^2 else 0) - cross (K a) (K b) := by
  have he : (∑ x, χ (x-a)*K a * conj (χ (x-b)*K b)) =
      ((if a = b then (p:ℂ) else 0)-1) * (K a * conj (K b)) := by
    rw [← correlation hχ a b,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul]
    ring
  simp only [cross,← Complex.re_sum,he,sub_mul,one_mul,Complex.sub_re]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl,if_pos rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
  simp [h]

theorem energy_identity (hχ : χ ≠ 1) (K : ZMod p → ℂ) :
    ∑ x, ‖raw χ K x‖^2 = (p:ℝ) * (∑ a, ‖K a‖^2) - ‖∑ a, K a‖^2 := by
  have hx : (∑ a, ∑ b, cross (K a) (K b)) = ‖∑ a, K a‖^2 := by
    rw [← cross_self]
    simp only [cross,map_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
    exact sum_comm
  unfold raw
  rw [sum_energy univ (fun a x => χ (x-a)*K a)]
  simp only [cross_terms hχ,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,hx]

theorem energy_bound (hχ : χ ≠ 1) {K : ZMod p → ℂ} (hk : ∀ x, ‖K x‖ ≤ R) :
    avg (fun x => ‖raw χ K x / (p:ℂ)‖^2) ≤ R^2 / p := by
  have hp := (Fact.out : p.Prime).pos
  have hb : (∑ a, ‖K a‖^2) ≤ (p:ℝ)*R^2 := by
    refine (sum_le_sum (s := univ) fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hk a) 2).trans_eq ?_
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  simp only [avg,norm_div,div_pow,Complex.norm_natCast,← sum_div,ZMod.card,energy_identity hχ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)^2)]
  exact (sub_le_self _ (sq_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg p)).trans_eq (by ring))

end Pythagorean.PrimeWave

