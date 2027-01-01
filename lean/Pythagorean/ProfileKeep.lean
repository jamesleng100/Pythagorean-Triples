import Pythagorean.ProfileError
import Pythagorean.ProfileCancel

/-!
# The conditional comparison may use a different model for each test
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Finset Concentration Pythagorean.Cube Sieve
open scoped Classical

variable {Q N : ℕ} {L : Eight → Lattice} {E : Finset ℕ} {ε ρ τ : ℝ}
    {G : Type} [CommGroup G] {r : Plane Q} {V : ℕ → G} {S : ZMod Q → G} {U : D →* G}

theorem variation_test (r : Plane Q) (ψ : Eight → G →* Circle)
    (he : ∀ i, SameTest N E (quotient U S) V (ψ i)) :
    ‖(∑ z ∈ points L r N, phase ψ (valuesAt L U z / shifts L S r)) -
      ∑ z ∈ points L r N, phase ψ (evaluate L V z)‖ ≤ 2 * charge L E r N := by
  rw [← sum_sub_distrib,charge,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  by_cases hb : bad L E z
  · rw [flag,if_pos hb,mul_one]
    refine (norm_sub_le _ _).trans ?_
    simp [phase,norm_prod,Circle.norm_coe]
    <;> norm_num
  obtain ⟨hs,hr⟩ := mem_filter.mp hz
  have hm : phase ψ (valuesAt L U z / shifts L S r) = phase ψ (evaluate L V z) := by
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨hn,hx,_⟩ := line_nat hs i
    have hv := he i _ hn hx (fun h => hb ⟨i,h⟩)
    rw [quotient,line_cast Q hs,hr] at hv
    exact congrArg (fun a : Circle => (a:ℂ)) hv
  rw [hm,sub_self,norm_zero,flag,if_neg hb,mul_zero]

def Admissible (L : Eight → Lattice) (r : Plane Q) (N : ℕ) (E : Finset ℕ)
    (T : ℕ → G) (ε ρ : ℝ) (ψ : Eight → G →* Circle) :=
  ∃ V : ℕ → G, (∀ i, SameTest N E T V (ψ i)) ∧
    ‖diffLaw L r N V ψ‖ ≤ ε + ρ/4 * mass L r N

theorem keep_test (hn : 0 < N) (he : (E.card:ℝ) ≤ τ*(2*N))
    (ht : Fintype.card Eight * (2*τ) ≤ ρ/4)
    (hc : ∀ ψ, Admissible L r N E (quotient U S) ε ρ ψ)
    (hk : (keep L E r N ε ρ).Nonempty) :
    ScalarNear (fun z : keep L E r N ε ρ => valuesAt L U z.val / shifts L S r)
      (fun n : Interval N => quotient U S n.val) ρ := by
  apply close_of_count hk (fun z => valuesAt L U z / shifts L S r) (quotient U S) N
  intro ψ
  have hh : good L E r N ε ρ := by
    by_contra h
    simp [keep,h] at hk
  rw [keep,if_pos hh]
  obtain ⟨V,hv,hu⟩ := hc ψ
  have h₁ := variation_test (L := L) r ψ hv
  rw [show ρ/4 = ρ/2/2 by ring] at hu
  have h₂ := law_count ψ hu
  have h₃ := (product_change hn he ψ hv).trans ht
  let a := (points L r N).card
  have h₄ : ‖(∏ i, intLaw N V (ψ i)) * (a:ℂ) -
      (∏ i, intLaw N (quotient U S) (ψ i)) * (a:ℂ)‖ ≤ ρ/4 * a := by
    rw [norm_sub_rev,← sub_mul,norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ z ∈ points L r N, phase ψ (evaluate L V z)) _).trans
    ((add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _
      ((∏ i, intLaw N V (ψ i)) * (a:ℂ)) _).trans (add_le_add h₂ h₄))).trans ?_)
  unfold good at hh
  unfold a
  linarith only [hh]

end Pythagorean.Profiles

