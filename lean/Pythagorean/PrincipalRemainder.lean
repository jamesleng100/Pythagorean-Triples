import Mathlib

/-!
# A polynomial with one isolated exponent modulo q

Only the identity permutation has to be separated in the determinant.
-/

noncomputable section

namespace Pythagorean.Principal

open Polynomial Finset
open scoped Classical

variable {K I : Type} [Field K] [Fintype I] {q : ℕ}

theorem mod_power (x : K[X]) (q n : ℕ) : x^q - 1 ∣ x^n - x^(n%q) := by
  have he : x^n - x^(n%q) = ((x^q)^(n/q)-1)*x^(n%q) := by
    rw [← pow_mul,sub_mul,one_mul,← pow_add,Nat.div_add_mod]
  rw [he]
  exact dvd_mul_of_dvd_left ⟨∑ i ∈ range (n/q), (x^q)^i, by
    rw [mul_comm,geom_sum_mul]⟩ _

def sumPower (c : I → K) (e : I → ℕ) := ∑ i, C (c i) * X^(e i)

theorem short_nonzero {c : I → K} {e : I → ℕ} (i : I) (hi : c i ≠ 0)
    (hs : ∀ j, e i = e j → i = j) (hb : ∀ j, e j < q) :
    sumPower c e ≠ 0 ∧ (sumPower c e).natDegree < q := by
  have h (n : ℕ) : (sumPower c e).coeff n = ∑ j, if n = e j then c j else 0 := by
    simp only [sumPower,finsetSum_coeff,coeff_C_mul_X_pow]
  have hn : sumPower c e ≠ 0 := by
    intro he
    apply hi
    have hh := h (e i)
    rw [he,coeff_zero,sum_eq_single i,if_pos rfl] at hh
    · exact hh.symm
    · intro j _ hj
      exact if_neg (fun ht => hj (hs j ht).symm)
    simp
  refine ⟨hn,?_⟩
  by_contra! hd
  have he : (sumPower c e).leadingCoeff = 0 := by
    rw [leadingCoeff,h]
    exact sum_eq_zero fun j _ => if_neg (ne_of_gt ((hb j).trans_le hd))
  exact hn (leadingCoeff_eq_zero.mp he)

theorem unique_power {c : I → K} {e : I → ℕ} (hq : 0 < q) (i : I) (hi : c i ≠ 0)
    (hs : ∀ j, e i % q = e j % q → i = j) :
    ¬ (X^q - 1 : K[X]) ∣ sumPower c e := by
  let f := fun j => e j % q
  obtain ⟨hn,hd⟩ := short_nonzero (e := f) i hi hs (fun j => Nat.mod_lt _ hq)
  have hh : (X^q - 1 : K[X]) ∣ sumPower c e - sumPower c f := by
    rw [sumPower,sumPower,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (mod_power X q (e j)) _
  intro h
  have ht := dvd_sub h hh
  rw [sub_sub_cancel] at ht
  have hl := natDegree_le_of_dvd ht hn
  have he : (X^q - 1 : K[X]).natDegree = q := by
    simpa only [map_one] using natDegree_X_pow_sub_C (n := q) (r := (1 : K))
  exact hd.not_ge (he ▸ hl)

end Pythagorean.Principal

