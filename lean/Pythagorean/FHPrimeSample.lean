import Pythagorean.FHPrefix

/-!
# Prime samples and a finite variance inequality for their divisor counts
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

def mass (s : Finset ℕ) := ∑ p ∈ s, 1/(p:ℝ)
def divisorCount (s : Finset ℕ) (n : ℕ) := ∑ p ∈ s, flag (p ∣ n)
def deviationSq (s : Finset ℕ) (n : ℕ) := (divisorCount s n - mass s)^2

/-- Put together disjoint finite blocks from Mathlib's elementary proof of
the divergence of the reciprocal prime sum. -/
theorem primes_after (Y j : ℕ) :
    ∃ s : Finset ℕ, (j:ℝ)/2 ≤ mass s ∧ ∀ p ∈ s, Nat.Prime p ∧ Y < p := by
  induction j with
  | zero => exact ⟨∅,by simp [mass],by simp⟩
  | succ j ih =>
    obtain ⟨s,hs,ha⟩ := ih
    let k := max Y (s.sup id) + 1
    let t := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
    have ht : 1/2 ≤ mass t := one_half_le_sum_primes_ge_one_div k
    have hu (p : ℕ) (hp : p ∈ t) : Nat.Prime p ∧ k ≤ p := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hp
      have hpr := Nat.prime_of_mem_primesBelow h
      exact ⟨hpr,by simpa [Nat.primesBelow,hpr] using h'⟩
    have hd : Disjoint s t := disjoint_left.mpr fun p hp hp' => by
      have hl : p ≤ s.sup id := le_sup (f := id) hp
      have hh := (hu p hp').2
      unfold k at hh
      omega
    refine ⟨s ∪ t,?_,?_⟩
    · rw [mass,sum_union hd,Nat.cast_succ,add_div]
      exact add_le_add hs ht
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact ha p h
    obtain ⟨hp',hl⟩ := hu p h
    exact ⟨hp',lt_of_lt_of_le (by unfold k; omega) hl⟩

variable {N M p q : ℕ} {s : Finset ℕ}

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

theorem div_length (hN : N ≤ M) (hp : 0 < p) :
    ((N/p:ℕ):ℝ) ≤ (M:ℝ)*(1/(p:ℝ)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast (Nat.div_mul_le_self N p).trans hN

theorem divisor_sum (N : ℕ) (hp : 0 < p) :
    ∑ n ∈ Icc 1 N, flag (p ∣ n) = ((N/p:ℕ):ℝ) := by
  have hi : Function.Injective (p * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp he
  have he (n : ℕ) : flag (p ∣ n) = if p ∣ n then (1:ℝ) else 0 := by
    by_cases h : p ∣ n <;> simp [flag,h]
  simp only [he]
  rw [← sum_filter,divisor_set _ hp,sum_const,card_image_of_injective _ hi]
  simp [Nat.card_Icc]

theorem divisor_prod (N : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Icc 1 N, flag (p ∣ n) * flag (q ∣ n)) ≤
      (N:ℝ)*(1/p)*(1/q) + if p = q then (N:ℝ)*(1/p) else 0 := by
  by_cases he : p = q
  · subst q
    simp only [flag_mul,and_self,if_true,divisor_sum N hp.pos]
    exact le_add_of_nonneg_of_le (by positivity) (div_length le_rfl hp.pos)
  have hc := (Nat.coprime_primes hp hq).mpr he
  have h (n : ℕ) : (p ∣ n ∧ q ∣ n) ↔ p*q ∣ n :=
    ⟨fun a => hc.mul_dvd_of_dvd_of_dvd a.1 a.2,
      fun a => ⟨(dvd_mul_right p q).trans a,(dvd_mul_left q p).trans a⟩⟩
  simp only [flag_mul,h,divisor_sum N (mul_pos hp.pos hq.pos),if_neg he,add_zero]
  exact (div_length le_rfl (mul_pos hp.pos hq.pos)).trans_eq (by rw [Nat.cast_mul]; ring)

theorem divisor_mean_lower (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (N:ℝ)*mass s - s.card ≤ ∑ n ∈ Icc 1 N, divisorCount s n := by
  simp only [divisorCount,mass,mul_sum]
  rw [sum_comm (s := Icc 1 N)]
  have he : (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
  rw [he,← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have ht := (hs p hp).pos
  rw [divisor_sum N ht,← mul_div_assoc,mul_one,sub_le_iff_le_add,
    div_le_iff₀ (Nat.cast_pos.mpr ht)]
  have hv : N ≤ (N/p+1)*p := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/p) p]
    have := Nat.mod_add_div N p
    have := Nat.mod_lt N ht
    omega
  exact_mod_cast hv

theorem divisor_second (N : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ n ∈ Icc 1 N, (divisorCount s n)^2) ≤ (N:ℝ)*mass s*mass s + N*mass s := by
  have he (n : ℕ) : (divisorCount s n)^2 =
      ∑ p ∈ s, ∑ q ∈ s, flag (p ∣ n)*flag (q ∣ n) := by
    rw [sq,divisorCount,sum_mul]
    simp only [mul_sum]
  simp only [he]
  rw [sum_comm]
  have he' : (N:ℝ)*mass s*mass s + N*mass s =
      ∑ p ∈ s, ((N:ℝ)*(1/p)*mass s + N*(1/p)) := by
    rw [sum_add_distrib,← sum_mul,← mul_sum,mass]
  rw [he']
  apply sum_le_sum
  intro p hp
  rw [sum_comm]
  refine (sum_le_sum (fun q hq => divisor_prod N (hs p hp) (hs q hq))).trans_eq ?_
  rw [sum_add_distrib,← mul_sum]
  simp [mass,hp]

/-- A uniform estimate with an explicit length threshold. -/
theorem divisor_variance (hs : ∀ p ∈ s, Nat.Prime p) (hN : 2*s.card ≤ N) :
    (∑ n ∈ Icc 1 N, deviationSq s n) ≤ 2 * mass s * N := by
  have hm : 0 ≤ mass s := sum_nonneg fun p _ => by positivity
  have h : 2*(s.card:ℝ) ≤ N := by exact_mod_cast hN
  have hl := mul_le_mul_of_nonneg_right (divisor_mean_lower N hs) hm
  have hu := mul_le_mul_of_nonneg_right h hm
  have he (n : ℕ) : deviationSq s n =
      (divisorCount s n)^2 - 2 * (divisorCount s n * mass s) + (mass s)^2 := by
    unfold deviationSq
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  linarith only [hl,hu,divisor_second N hs]

end Pythagorean.Cube.FH
