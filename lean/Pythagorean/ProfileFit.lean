import Pythagorean.ProfileSplit
import Pythagorean.ProfileTest

/-!
# Uniform fit for all the predictable restrictions
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Finset Residues Sieve Filter Pythagorean.Cube
open scoped Classical

variable {a b H ℓ J K N : ℕ} {B : Set ℕ} {τ : ℝ}
    {F : Type} [CommGroup F] {A : D →* F}

theorem exclusions
    (hl : (∑ p ∈ primes a, 1/(p:ℝ)^J) ≤ τ/3)
    (hm : (∑ p ∈ tailPrimes B a b, 1/(p:ℝ)^K) ≤ τ/3)
    (ht : ∀ X, ((excluded X 1 (tailPrimes B b X)).card:ℝ) ≤ τ/3*X) (N : ℕ) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ τ*(2*N) ∧ ∀ n ∉ E, n ∉ excluded (2*N) J (primes a) ∧
      n ∉ excluded (2*N) K (tailPrimes B a b) ∧ n ∉ excluded (2*N) 1 (tailPrimes B b (2*N)) := by
  let X := 2*N
  let A := excluded X J (primes a)
  let F := excluded X K (tailPrimes B a b)
  let E := excluded X 1 (tailPrimes B b X)
  refine ⟨A ∪ F ∪ E,?_,fun n h => ⟨fun h' => h (mem_union_left _ (mem_union_left _ h')),
    fun h' => h (mem_union_left _ (mem_union_right _ h')),fun h' => h (mem_union_right _ h')⟩⟩
  have h₁ : (A.card:ℝ) ≤ τ/3*X :=
    (excluded_bound X J (fun _ hp => (mem_primes.mp hp).1)).trans
      (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
  have h₂ : (F.card:ℝ) ≤ τ/3*X :=
    (excluded_bound X K (fun _ hp => (mem_tail.mp hp).1)).trans
      (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))
  have h₃ : (E.card:ℝ) ≤ τ/3*X := ht _
  have hc : ((A ∪ F ∪ E).card:ℝ) ≤ A.card + (F.card:ℝ) + E.card := by
    exact_mod_cast (card_union_le (A ∪ F) E).trans
      (Nat.add_le_add_right (card_union_le A F) _)
  refine hc.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_)
  unfold X
  push_cast
  ring

namespace Chart

variable (C : Chart A (primes b) H B)

theorem tested_fit {G : Type} [CommGroup G] {f : F →* G} {U W V : D →* G}
    (hw : C.Correct f U W) (hv : Agrees W V B a)
    (hab : a ≤ b) (hB : ∀ p ∈ primes b, p ∈ B)
    (hl : ℓ.Prime) (ha : ℓ ≤ a) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ d : ℕ, x^(ℓ^d) = 1)
    (h₁ : (∑ p ∈ primes a, 1/(p:ℝ)^J) ≤ τ/3)
    (h₂ : (∑ p ∈ tailPrimes B a b, 1/(p:ℝ)^K) ≤ τ/3)
    (h₃ : ∀ X, ((excluded X 1 (tailPrimes B b X)).card:ℝ) ≤ τ/3*X) (N : ℕ) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ τ*(2*N) ∧
      ∀ ψ : G →* Circle, Predictable A (ψ.comp f) → ∀ n : ℕ, 0 < n → n ≤ 2*N → n ∉ E →
        ψ (quotient U (C.low f W hl (primes a) J) n) =
          ψ (model V (C.high f W (tailPrimes B a b) K) n) := by
  obtain ⟨E,he,hs⟩ := exclusions h₁ h₂ h₃ N
  refine ⟨E,he,fun ψ hψ n hn hx h => ?_⟩
  obtain ⟨hm,hj,hk⟩ := hs n h
  exact restricted_fit C hw hv hab hB hl ha hh hF hψ hn hx hm hj hk

theorem tested_moving {ι : Type} {P : Ultrafilter ι}
    {G : ι → Type} [∀ k, CommGroup (G k)] {U W V : ∀ k, D →* G k}
    {f : ∀ k, F →* G k} {ψ : ∀ k, Eight → G k →* Circle} {ξ : Eight → F →* Circle}
    (hw : ∀ k, C.Correct (f k) (U k) (W k)) (hv : ∀ k, Agrees (W k) (V k) B a)
    (hB : ∀ p ∈ primes b, p ∈ B) (hu : Fixed P U f A B)
    (hψ : Restricts P f ψ ξ) (hx : ∀ i, Predictable A (ξ i)) (i : Eight) :
    Moving P (fun k => (ψ k i).comp (V k)) := by
  intro p hp
  by_cases he : p ≤ a ∨ p ∈ B
  · exact Eventually.of_forall fun k => by
      rw [MonoidHom.comp_apply,hv k p hp,if_pos he,map_one]
  have hb : p ∉ B := fun h => he (Or.inr h)
  filter_upwards [hu p hp hb,hψ] with k hk hr
  rw [MonoidHom.comp_apply,hv k p hp,if_neg he]
  exact C.correct_prime (hw k) (by rw [hr i]; exact hx i) hB hp hb hk

end Chart

end Pythagorean.Profiles

