import Pythagorean.FHSmallPart

/-!
# A uniform tail bound for the part supported on primes up to K
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

namespace Sampling

variable {K N p : ℕ}

theorem order_comparison (hp : p.Prime) (hl : p ≤ K) (N : ℕ) :
    K * N.factorial.factorization p ≤ (4*N)*K.factorial.factorization p := by
  have h₁ : K/p ≤ K.factorial.factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero K)).mpr (Nat.factorial_dvd_factorial (Nat.mul_div_le K p))
    have ha := h p
    rw [Nat.factorization_factorial_mul hp] at ha
    omega
  have h₂ : K ≤ 2 * (K.factorial.factorization p * p) := by
    have ha := Nat.mod_add_div K p
    have hb := Nat.mod_lt K hp.pos
    have hc := Nat.mul_le_mul_left p h₁
    have hd : p ≤ p * K.factorial.factorization p :=
      Nat.le_mul_of_pos_right _ ((Nat.div_pos hl hp.pos).trans_le h₁)
    rw [mul_comm (K.factorial.factorization p)]
    omega
  have h₃ := Nat.le_div_iff_mul_le (show 0 < p-1 from Nat.sub_pos_of_lt hp.one_lt)
    |>.mp (Nat.factorization_factorial_le_div_pred hp N)
  have h₄ : p * N.factorial.factorization p ≤ 2*N := by
    have hc := Nat.mul_le_mul_left (N.factorial.factorization p)
      (by have := hp.two_le; omega : p ≤ 2*(p-1))
    rw [mul_comm p]
    nlinarith only [h₃,hc]
  calc
    _ ≤ 2 * (K.factorial.factorization p * p) * N.factorial.factorization p :=
      Nat.mul_le_mul_right _ h₂
    _ = (2*K.factorial.factorization p)*(p*N.factorial.factorization p) := by ring
    _ ≤ (2*K.factorial.factorization p)*(2*N) := Nat.mul_le_mul_left _ h₄
    _ = _ := by ring

theorem part_product (K N : ℕ) :
    (∏ n ∈ Icc 1 N, smallPart K n)^K ∣ K.factorial^(4*N) := by
  have ht (n) (hn : n ∈ Icc 1 N) := (small_part_pos K (mem_Icc.mp hn).1).ne'
  have hn : (∏ n ∈ Icc 1 N, smallPart K n) ≠ 0 := prod_ne_zero_iff.mpr ht
  have hd : (∏ n ∈ Icc 1 N, smallPart K n) ∣ N.factorial := by
    rw [← prod_Ico_id_eq_factorial N,show Ico 1 (N+1) = Icc 1 N by
      ext x; simp only [mem_Ico,mem_Icc]; omega]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun n _ => small_part_dvd K n
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hn)
    (pow_ne_zero _ (Nat.factorial_ne_zero K))).mp
  intro p hp
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases h : p ≤ K
  · exact (Nat.mul_le_mul_left K
      (((Nat.factorization_le_iff_dvd hn (Nat.factorial_ne_zero N)).mpr hd) p)).trans
      (order_comparison hp h N)
  simp [Nat.factorization_prod_apply ht,small_part_order,h]

theorem tail_card (hk : 1 < K) (N : ℕ) :
    2 * ((Icc 1 N).filter fun n => K^8 < smallPart K n).card ≤ N := by
  let B := (Icc 1 N).filter fun n => K^8 < smallPart K n
  have h₀ : K^(8*B.card) ≤ ∏ n ∈ Icc 1 N, smallPart K n := by
    rw [pow_mul,← prod_const]
    refine le_trans (prod_le_prod' (s := B) (f := fun _ => K^8) (g := smallPart K)
      (fun n hn => (mem_filter.mp hn).2.le)) ?_
    exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      (fun n hn _ => small_part_pos K (mem_Icc.mp hn).1)
  have h₁ := Nat.le_of_dvd (pow_pos (Nat.factorial_pos K) _) (part_product K N)
  have h₂ := (Nat.pow_le_pow_left h₀ K).trans (h₁.trans
    (Nat.pow_le_pow_left (Nat.factorial_le_pow K) (4*N)))
  rw [← pow_mul,← pow_mul,Nat.pow_le_pow_iff_right hk,mul_comm K] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (by omega)
  change 2 * B.card ≤ N
  omega

theorem many_small (hk : 1 < K) (N : ℕ) :
    N ≤ 2*((Icc 1 N).filter fun n => smallPart K n ≤ K^8).card := by
  have h := card_filter_add_card_filter_not (s := Icc 1 N) (fun n => smallPart K n ≤ K^8)
  simp only [not_le,Nat.card_Icc] at h
  have ht := tail_card hk N
  omega

end Sampling

end Pythagorean.Cube.FH
