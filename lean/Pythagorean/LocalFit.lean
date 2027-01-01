import Pythagorean.LocalArithmetic
import Pythagorean.LocalLaws
import Pythagorean.PrincipalMultiplier

/-!
# Recovering the original homomorphism outside a small set of integers
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Sieve Finset Concentration
open scoped Classical

variable {Q N a b H K : ℕ} {B : Set ℕ} {G : Type} [CommGroup G]
    {U V : D →* G} {T : ℕ → G} {S : ZMod Q → G} {τ : ℝ}

def Fit (N : ℕ) (U : D →* G) (S : ZMod Q → G) (T : ℕ → G) (τ : ℝ) :=
  ∃ E : Finset ℕ, (E.card:ℝ) ≤ τ*(2*N) ∧
    ∀ n : ℕ, 0 < n → n ≤ 2*N → n ∉ E → U (posNat n) = S n * T n

theorem fit_tables (h : Agrees U V B a)
    (hl : (∑ p ∈ primes a, 1/(p:ℝ)^H) ≤ τ/3)
    (hm : (∑ p ∈ tailPrimes B a b, 1/(p:ℝ)^K) ≤ τ/3)
    (ht : ∀ X, ((excluded X 1 (tailPrimes B b X)).card:ℝ) ≤ τ/3*X) (N : ℕ) :
    Fit N U (table U (primes a) H) (model V (table U (tailPrimes B a b) K)) τ := by
  let X := 2*N
  let A := excluded X H (primes a)
  let F := excluded X K (tailPrimes B a b)
  let E := excluded X 1 (tailPrimes B b X)
  refine ⟨A ∪ F ∪ E,?_,?_⟩
  · have h₁ : (A.card:ℝ) ≤ τ/3*X :=
      (excluded_bound X H (fun _ hp => (mem_primes.mp hp).1)).trans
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
  intro n hn hx he
  simp only [mem_union,not_or] at he
  exact factored h hn hx he.1.1 he.1.2 he.2

theorem Fit.few [NeZero Q] (hf : Fit N U S T τ) (hn : 0 < N) :
    FewRatios (fun n : Interval N => U (posNat n.val)) (fun n => T n.val) Q τ := by
  obtain ⟨E,he,hgood⟩ := hf
  let R := univ.image S
  refine ⟨R,card_image_le.trans_eq (by rw [card_univ,ZMod.card]),?_⟩
  let ker (P : Interval N → Prop) := univ.filter P
  have hmem (P : Interval N → Prop) {x} (h : x ∈ ker P) : P x := (mem_filter.mp h).2
  let A := ker (fun n => U (posNat n.val) / T n.val ∉ R)
  have hc : A.card ≤ E.card := by
    refine card_le_card_of_injOn (fun n : Interval N => n.val) ?_
      (Subtype.val_injective.injOn)
    intro n hn'
    by_contra hh
    have hx := n.property
    simp only [PrimeScale.interval,mem_Icc,Nat.floor_natCast] at hx
    have hv := hgood _ hx.1 hx.2 hh
    have hv' : U (posNat n.val) / T n.val ∉ R := hmem _ hn'
    apply hv'
    rw [hv,mul_div_cancel_right]
    exact mem_image_of_mem _ (mem_univ _)
  change avg (fun n : Interval N => flag (U (posNat n.val) / T n.val ∉ R)) ≤ τ
  have hcard : (Fintype.card (Interval N):ℝ) = 2*(N:ℝ) := by
    rw [Fintype.card_coe]
    simp only [PrimeScale.interval,Nat.card_Icc,Nat.floor_natCast,Nat.add_sub_cancel]
    rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [avg_flag,hcard]
  change (A.card:ℝ) / (2*(N:ℝ)) ≤ τ
  exact (div_le_iff₀ (by positivity : 0 < 2*(N:ℝ))).mpr ((Nat.cast_le.mpr hc).trans he)

end Pythagorean.Residues

