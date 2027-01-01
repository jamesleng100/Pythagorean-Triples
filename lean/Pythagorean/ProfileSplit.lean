import Pythagorean.ProfileLow
import Pythagorean.ProfileHigh
import Pythagorean.ProfileCancel

/-!
# A common exceptional set for all predictable tests

The actual residual is a quotient by the low period. This is needed
for unpredictable tests. For predictable tests its values after applying
the character agree with those of the high-period model off the same set.
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Finset Residues Sieve
open scoped Classical

variable {a b H ℓ J K n X : ℕ} {B : Set ℕ} {s t u : Finset ℕ}
    {F G : Type} [CommGroup F] [CommGroup G] {A : D →* F}
    {U W V : D →* G} {f : F →* G} {ψ : G →* Circle}

theorem split_sets (hab : a ≤ b) (hB : ∀ p ∈ primes b, p ∈ B) :
    Disjoint (primes a) (tailPrimes B a b) ∧
      primes b = primes a ∪ tailPrimes B a b := by
  refine ⟨Finset.disjoint_left.mpr fun p hp h => (tail_spec h).2.2.not_ge
    (mem_primes.mp hp).2,?_⟩
  ext p
  rw [mem_union,mem_tail,mem_primes,mem_primes]
  constructor
  · rintro ⟨hp,hb⟩
    rcases le_or_gt p a with h|h
    · exact Or.inl ⟨hp,h⟩
    exact Or.inr ⟨hp,hb,hB _ (mem_primes.mpr ⟨hp,hb⟩),h⟩
  rintro (⟨hp,h⟩|⟨hp,h,_⟩)
  · exact ⟨hp,h.trans hab⟩
  exact ⟨hp,h⟩

theorem join_restriction (C : Chart A s H B) (hw : C.Correct f U W)
    (hξ : Predictable A (ψ.comp f)) (hn : 0 < n)
    (hd : Disjoint t u) (he : s = t ∪ u)
    (h : W (posNat n) = piece W t n * (piece W u n * V (posNat n))) :
    ψ (U (posNat n)) =
      ψ (piece W t n * f (C.unitProduct t n)) *
        ψ (piece W u n * f (C.unitProduct u n) * V (posNat n)) := by
  have hs : C.unitProduct s n = C.unitProduct t n * C.unitProduct u n := by
    unfold Chart.unitProduct
    exact (congrArg (fun z => ∏ p ∈ z, C.value p (localUnit p H n)) he).trans (prod_union hd)
  rw [C.correct_nat hw hξ hn,h,hs,map_mul f]
  simp only [map_mul]
  ac_rfl

theorem restricted_fit (C : Chart A (primes b) H B) (hw : C.Correct f U W)
    (hv : Agrees W V B a) (hab : a ≤ b) (hB : ∀ p ∈ primes b, p ∈ B)
    (hl : ℓ.Prime) (ha : ℓ ≤ a) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ d : ℕ, x^(ℓ^d) = 1) (hξ : Predictable A (ψ.comp f))
    (hn : 0 < n) (hx : n ≤ X)
    (h₁ : n ∉ excluded X J (primes a)) (h₂ : n ∉ excluded X K (tailPrimes B a b))
    (h₃ : n ∉ excluded X 1 (tailPrimes B b X)) :
    ψ (quotient U (C.low f W hl (primes a) J) n) =
      ψ (model V (C.high f W (tailPrimes B a b) K) n) := by
  obtain ⟨hd,he⟩ := split_sets hab hB
  have ht : primes a ⊆ primes b := by rw [he]; exact subset_union_left
  have hu : tailPrimes B a b ⊆ primes b := by rw [he]; exact subset_union_right
  have hp := outside_excluded hn hx h₁
  have hq := outside_excluded hn hx h₂
  have hj := factored hv hn hx h₁ h₂ h₃
  rw [table_eq W (fun p h => C.prime _ (ht h)) hn hp,
    table_eq W (fun p h => C.prime _ (hu h)) hn hq] at hj
  rw [quotient,map_div,C.low_nat f W hl hh hF hξ ht (mem_primes.mpr ⟨hl,ha⟩) hn hp,
    model,C.high_nat f W hu hn hq,join_restriction C hw hξ hn hd he hj,
    mul_div_cancel_left]

end Pythagorean.Profiles

