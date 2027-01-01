import Pythagorean.LocalPeriod
import Pythagorean.SignalAvoid

/-!
# Splitting completely multiplicative data at finite and infinite prime sets
-/

noncomputable section

namespace Pythagorean.Residues

open Finset
open scoped Classical

variable {G : Type} [CommGroup G] {s t : Finset ℕ} {p n : ℕ}

theorem extend_nat (a : ℕ → G)
    (ha : ∀ m n, 0 < m → 0 < n → a (m*n) = a m * a n) :
    ∃ f : D →* G, ∀ n, 0 < n → f (posNat n) = a n := by
  obtain ⟨f,hf⟩ := extend_multiplicative a ha
  have ho : posNat 1 = 1 := by
    apply Subtype.ext
    rw [posNat_val Nat.zero_lt_one]
    exact Nat.cast_one
  have he : a 1 = 1 := by
    apply mul_left_cancel (a := a 1)
    rw [← ha _ _ Nat.zero_lt_one Nat.zero_lt_one,one_mul,mul_one]
  refine ⟨f,fun m hm => ?_⟩
  simpa only [ho,he,div_one] using hf m 1 hm Nat.zero_lt_one

theorem prime_hom (a : ℕ → G) :
    ∃ f : D →* G, ∀ p : ℕ, p.Prime → f (posNat p) = a p := by
  let b := fun n : ℕ => (n.primeFactorsList.map a).prod
  have hb (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : b (m*n) = b m * b n := by
    have h := ((Nat.perm_primeFactorsList_mul hm.ne' hn.ne').map a).prod_eq
    simpa only [List.map_append,List.prod_append] using h
  obtain ⟨f,hf⟩ := extend_nat b hb
  exact ⟨f,fun p hp => (hf p hp.pos).trans (by simp [b,Nat.primeFactorsList_prime hp])⟩

theorem piece_hom (U : D →* G) (s : Finset ℕ) :
    ∃ f : D →* G, ∀ n, 0 < n → f (posNat n) = piece U s n := by
  apply extend_nat
  intro m n hm hn
  simp only [piece,Nat.factorization_mul hm.ne' hn.ne',Finsupp.add_apply,pow_add,
    prod_mul_distrib]

theorem piece_prime (U : D →* G) (s : Finset ℕ) (hp : p.Prime) :
    piece U s p = if p ∈ s then U (posNat p) else 1 := by
  rw [piece,hp.factorization]
  by_cases h : p ∈ s
  · rw [if_pos h,prod_eq_single_of_mem p h]
    · simp
    intro q _ hq
    simp [Finsupp.single_apply,hq.symm]
  rw [if_neg h]
  exact prod_eq_one fun q hq => by
    have he : p ≠ q := fun e => h (e.symm ▸ hq)
    simp [Finsupp.single_apply,he]

theorem piece_split (U V : D →* G) (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n →
      U (posNat p) / (if p ∈ s then U (posNat p) else 1) =
        (if p ∈ t then U (posNat p) else 1) * V (posNat p)) :
    U (posNat n) / piece U s n = piece U t n * V (posNat n) := by
  obtain ⟨f,hf⟩ := piece_hom U s
  obtain ⟨g,hg⟩ := piece_hom U t
  have hu := Signal.from_prime_values ((U/f)/(g*V)) hn (by
    intro p hp hd
    rw [MonoidHom.div_apply,MonoidHom.div_apply,MonoidHom.mul_apply,hf _ hp.pos,hg _ hp.pos,
      piece_prime U s hp,piece_prime U t hp,div_eq_one]
    exact h p hp hd)
  rw [MonoidHom.div_apply,MonoidHom.div_apply,MonoidHom.mul_apply,hf _ hn,hg _ hn,
    div_eq_one] at hu
  exact hu

end Pythagorean.Residues

