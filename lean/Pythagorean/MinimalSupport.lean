import Mathlib

/-!
# Minimal primes detect dependence of pairs of coefficients

A relation a • x = b • y between vectors with a common annihilator
identifies the annihilators of a and b modulo that ideal. It therefore
forces a and b to vanish at exactly the same minimal primes. This
works without assuming that the ring is Noetherian.
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {I p : Ideal R} {a b : R}

theorem clear_at_prime (hp : p ∈ I.minimalPrimes) (ha : a ∈ p) :
    ∃ (s : R) (n : ℕ), s ∉ p ∧ s * a^n ∈ I := by
  let S : Submonoid R := {
    carrier := {x | ∃ (s : R) (n : ℕ), s ∉ p ∧ x = s * a^n}
    one_mem' := ⟨1,0,fun h => hp.1.1.ne_top (Ideal.eq_top_iff_one.mpr h),by simp⟩
    mul_mem' := by
      rintro _ _ ⟨u,m,hu,rfl⟩ ⟨v,n,hv,rfl⟩
      refine ⟨u*v,m+n,fun h => (hp.1.1.mem_or_mem h).elim hu hv,?_⟩
      rw [pow_add]
      ac_rfl
  }
  by_contra hn
  have hd : Disjoint (I : Set R) S := Set.disjoint_left.mpr (by
    rintro x hx ⟨s,n,hs,rfl⟩
    exact hn ⟨s,n,hs,hx⟩)
  obtain ⟨J,hJ,hle,hdis⟩ := Ideal.exists_le_prime_disjoint I S hd
  have hj : J ≤ p := by
    intro x hx
    by_contra h
    exact Set.disjoint_left.mp hdis hx ⟨x,0,h,by simp⟩
  have hh : p ≤ J := hp.2 ⟨hJ,hle⟩ hj
  exact Set.disjoint_left.mp hdis (hh ha)
    ⟨1,1,fun h => hp.1.1.ne_top (Ideal.eq_top_iff_one.mpr h),by simp⟩

theorem same_support (hp : p ∈ I.minimalPrimes)
    (h : ∀ r, r*a ∈ I ↔ r*b ∈ I) (ha : a ∈ p) : b ∈ p := by
  obtain ⟨s,n,hs,hh⟩ := clear_at_prime hp ha
  have he (m : ℕ) (r : R) (hr : r * a^m ∈ I) : r * b^m ∈ I := by
    induction m generalizing r with
    | zero => simpa only [pow_zero] using hr
    | succ m ih =>
      have ht : (r * a^m) * b ∈ I := (h _).mp (by rwa [mul_assoc,← pow_succ])
      rw [mul_right_comm] at ht
      rw [pow_succ',← mul_assoc]
      exact ih _ ht
  have hx := (hp.1.1.mem_or_mem (hp.1.2 (he n s hh))).resolve_left hs
  exact hp.1.1.mem_of_pow_mem n hx

theorem vanish_power (h : ∀ p ∈ I.minimalPrimes, a ∈ p) : ∃ n : ℕ, a^n ∈ I := by
  apply Ideal.mem_radical_iff.mp
  rw [← Ideal.sInf_minimalPrimes]
  exact Ideal.mem_sInf.mpr fun {p} hp => h p hp

structure Common (I : Ideal R) (x : M) : Prop where
  iff_zero : ∀ r : R, r ∈ I ↔ r • x = 0

theorem compare_values {x y : M} (hx : Common I x) (hy : Common I y)
    (hp : p ∈ I.minimalPrimes) (he : a • x = b • y) : a ∈ p ↔ b ∈ p := by
  have hh (r : R) : r*a ∈ I ↔ r*b ∈ I := by
    rw [hx.iff_zero,hy.iff_zero,mul_smul,mul_smul,he]
  exact ⟨same_support hp hh,same_support hp fun r => (hh r).symm⟩

end Pythagorean.Commuting

