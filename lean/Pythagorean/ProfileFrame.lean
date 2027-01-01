import Pythagorean.ProfileFit

/-!
# Cutoffs which may depend on the finite group and the exceptional set

The three preassigned quantities are the prime cutoff, a lower bound
for the precision of the unit factors, and an error budget.
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset Sieve Residues Concentration
open scoped Classical

variable {F : Type} [CommGroup F] {B : Set ℕ} {a b H₀ : ℕ} {τ : ℝ}

theorem sparse_initial (b : ℕ) : Sparse (Set.Iic b) := by
  intro ε he
  refine ⟨b,fun s hs => ?_⟩
  have hh : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
    (hs p hp).2.2.not_ge (hs p hp).2.1
  rwa [hh,sum_empty]

theorem tail_initial (B : Set ℕ) (b X : ℕ) :
    tailPrimes (B ∪ Set.Iic b) b X = tailPrimes B b X := by
  ext p
  rw [mem_tail,mem_tail,Set.mem_union,Set.mem_Iic]
  grind

structure Frame (A : D →* F) (B : Set ℕ) (a H₀ : ℕ) (τ : ℝ) where
  b : ℕ
  H : ℕ
  K : ℕ
  bad : Set ℕ
  sparse : Sparse bad
  sub : B ⊆ bad
  incl : ∀ p ∈ primes b, p ∈ bad
  cutoff : a ≤ b
  depth : 2 ≤ H
  precision : H₀ ≤ H
  C : Chart A (primes b) H bad
  middle : (∑ p ∈ tailPrimes bad a b, 1/(p:ℝ)^K) ≤ τ/3
  tail : ∀ X, ((excluded X 1 (tailPrimes bad b X)).card:ℝ) ≤ τ/3*X

theorem frame_exists [Finite F] (A : D →* F) (hb : Sparse B) (a H₀ : ℕ)
    (ht : 0 < τ) : Nonempty (Frame A B a H₀ τ) := by
  obtain ⟨q,T,hq,hT,ha⟩ := common_agreement A
  obtain ⟨Y,hY⟩ := exception_tail (hb.union hT) (by positivity : 0 < τ/3)
  let b := max Y (max a q)
  let H := max 2 (max H₀ q)
  let S := (B ∪ T) ∪ Set.Iic b
  have hs : Sparse S := (hb.union hT).union (sparse_initial b)
  have hu : Agreement A q S :=
    ha _ (fun _ h => Or.inl (Or.inr h)) (fun p hp => Or.inr (show p ≤ b from by
      unfold b; omega))
  have hd := dvd_period (b := b) (H := H) hq (by unfold b; omega) (by unfold H; omega)
  obtain ⟨C⟩ := chart_exists (s := primes b) (H := H)
    (fun _ hp => (mem_primes.mp hp).1) hs
    (fun ξ hξ m n hm hn he => hu ξ hξ m n hm hn (he.of_dvd hd))
  obtain ⟨K,_,hk⟩ := deep_cutoff (s := tailPrimes S a b) (fun _ hp => (mem_tail.mp hp).1)
    (by positivity : 0 < τ/3)
  refine ⟨⟨b,H,K,S,hs,fun _ h => Or.inl (Or.inl h),fun _ h => Or.inr (mem_primes.mp h).2,
    by unfold b; omega,by unfold H; omega,by unfold H; omega,C,hk.le,?_⟩⟩
  intro X
  unfold S
  rw [tail_initial]
  exact hY b (le_max_left _ _) X

end Pythagorean.Profiles

