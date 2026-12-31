import Pythagorean.LargeEnergy

/-!
# Writing the stripped character as an exponential sum
-/

noncomputable section

namespace Pythagorean.Concentration

open Sieve Finset

theorem prime_product {n U : ℕ} (hn : 0 < n) (hu : n ≤ U) :
    (∏ p ∈ primes U, posNat p ^ n.factorization p) = posNat n := by
  let v : D →* ℚ := ⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩
  apply Subtype.ext
  change v _ = v _
  rw [map_prod]
  calc
    _ = ∏ p ∈ primes U, ((↑(p ^ n.factorization p)) : ℚ) := by
      refine prod_congr rfl fun p hp => ?_
      rw [map_pow,Nat.cast_pow]
      exact congrArg (fun t : ℚ => t ^ n.factorization p) (posNat_val (prime (Y := U) ⟨p,hp⟩).pos)
    _ = _ := by rw [← Nat.cast_prod,factorization_through hn hu]; exact (posNat_val hn).symm

theorem strip_product (χ : D →* Circle) {n Y U : ℕ}
    (hn : 0 < n) (hu : n ≤ U) (hy : Y ≤ U) :
    stripped χ Y n = ∏ p ∈ band Y U, χ (posNat p) ^ n.factorization p := by
  have hs : primes Y ⊆ primes U := by
    intro p hp
    exact (place (prime (Y := Y) ⟨p,hp⟩) ((at_most (Y := Y) ⟨p,hp⟩).trans hy)).property
  have he : truncation χ Y n = ∏ p ∈ primes Y, χ (posNat p) ^ n.factorization p :=
    Finset.prod_coe_sort (primes Y) (fun p => χ (posNat p) ^ n.factorization p)
  rw [stripped,he,band,prod_sdiff_eq_div hs,← prime_product hn hu,map_prod]
  simp only [map_pow]

theorem wave_sum (s : Finset ℕ) (a : ℕ → ℝ) :
    wave (∑ i ∈ s, a i) = ∏ i ∈ s, wave (a i) := by
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,wave_add,ih]

theorem wave_mul (t : ℝ) (k : ℕ) : wave (t*k) = wave t ^ k := by
  induction k with
  | zero => simp [wave]
  | succ k ih => rw [Nat.cast_succ,mul_add,mul_one,wave_add,ih,pow_succ]

theorem stripped_phase (χ : D →* Circle) {n Y U : ℕ}
    (hn : 0 < n) (hu : n ≤ U) (hy : Y ≤ U) :
    (stripped χ Y n : ℂ) = wave (amount (angle χ) (band Y U) n) := by
  rw [strip_product χ hn hu hy,amount,wave_sum]
  change Circle.coeHom _ = _
  rw [map_prod]
  refine prod_congr rfl fun p _ => ?_
  rw [map_pow,wave_mul,angle,wave_arg]
  rfl

theorem amount_split {Y H U : ℕ} (h : Y ≤ H) (h' : H ≤ U) (θ : ℕ → ℝ) (n : ℕ) :
    amount θ (band Y U) n = amount θ (band Y H) n + amount θ (band H U) n := by
  have he : band Y U = band Y H ∪ band H U := by
    ext p
    rw [Finset.mem_union,band_member,band_member,band_member]
    constructor
    · rintro ⟨hp,ha,hb⟩
      rcases le_or_gt p H with hh | hh
      · exact Or.inl ⟨hp,ha,hh⟩
      · exact Or.inr ⟨hp,hh,hb⟩
    · rintro (⟨hp,ha,hb⟩ | ⟨hp,ha,hb⟩)
      · exact ⟨hp,ha,hb.trans h'⟩
      · exact ⟨hp,h.trans_lt ha,hb⟩
  have hd : Disjoint (band Y H) (band H U) := Finset.disjoint_left.mpr fun _ hp hp' =>
    (not_lt.mpr (band_member.mp hp).2.2) (band_member.mp hp').2.1
  rw [he,amount,sum_union hd]
  rfl

end Pythagorean.Concentration

