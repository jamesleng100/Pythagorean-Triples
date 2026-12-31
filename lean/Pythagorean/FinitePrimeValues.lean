import Pythagorean.FirstOrderPrime
import Pythagorean.SparsePrimes
import Pythagorean.PhaseLog

/-!
# A finite subgroup off a sparse set of primes
-/

noncomputable section

namespace Pythagorean.Sieve

open Concentration Finset

variable {G : Type} [CommGroup G] (η : D →* G) (H : Subgroup G)

def outside := {p : ℕ | η (posNat p) ∉ H}

def FinitePrimeValues (η : D →* G) : Prop :=
  ∃ H : Subgroup G, Finite H ∧ Sparse (outside η H)

def cutProduct (Y n : ℕ) := ∏ p : AtPrime Y, η (posNat p.val) ^ n.factorization p.val

theorem factor_tail {Y n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∈ outside η H → Y < p → ¬ p ∣ n) :
    η (posNat n) / cutProduct η Y n ∈ H := by
  let U := Y+n
  have hu : n ≤ U := by omega
  have hs : primes Y ⊆ primes U := by
    intro p hp
    exact (place (prime (Y := Y) ⟨p,hp⟩)
      ((at_most (Y := Y) ⟨p,hp⟩).trans (by unfold U; omega))).property
  have he : cutProduct η Y n = ∏ p ∈ primes Y, η (posNat p) ^ n.factorization p :=
    Finset.prod_coe_sort (primes Y) (fun p => η (posNat p) ^ n.factorization p)
  rw [he,← prime_product hn hu,map_prod]
  simp only [map_pow]
  rw [← prod_sdiff_eq_div hs]
  apply Subgroup.prod_mem
  intro p hp
  obtain ⟨ht,hy,_⟩ := band_member.mp (show p ∈ band Y U from hp)
  by_cases hc : η (posNat p) ∈ H
  · exact H.pow_mem hc _
  · rw [ord_zero (h p ht hc hy),pow_zero]
    exact H.one_mem

namespace Scales

variable (s : Scales) (z : s.Draw) {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N)

theorem cut_first :
    cutProduct η s.Y ((s.grid z A B ho).shape x).first = s.lowProduct z η := by
  refine prod_congr rfl fun p _ => ?_
  rw [s.first_order z p ho x]

theorem cut_second :
    cutProduct η s.Y ((s.grid z A B ho).shape x).second = s.highProduct z η := by
  refine prod_congr rfl fun p _ => ?_
  rw [s.second_order z p ho x]

theorem cut_third :
    cutProduct η s.Y ((s.grid z A B ho).shape x).third = 1 := by
  exact prod_eq_one fun p _ => by rw [s.third_order z p ho x,pow_zero]

theorem block_remainders (h : ¬ exceptional (outside η H) s.Y ((s.grid z A B ho).shape x)) :
    η (legOne ((s.grid z A B ho).shape x)) / s.lowProduct z η ∈ H ∧
    η (legTwo ((s.grid z A B ho).shape x)) / s.highProduct z η ∈ H := by
  let a := (s.grid z A B ho).shape x
  have h₁ := factor_tail η H (Y := s.Y) a.first_pos
    (fun p hp hb hy hd => h ⟨p,hp,hb,hy,Or.inl hd⟩)
  have h₂ := factor_tail η H (Y := s.Y) a.second_pos
    (fun p hp hb hy hd => h ⟨p,hp,hb,hy,Or.inr (Or.inl hd)⟩)
  have h₃ := factor_tail η H (Y := s.Y) a.third_pos
    (fun p hp hb hy hd => h ⟨p,hp,hb,hy,Or.inr (Or.inr hd)⟩)
  unfold a at h₁ h₂ h₃
  rw [cut_first] at h₁
  rw [cut_second] at h₂
  rw [cut_third,div_one] at h₃
  rw [legOne,legTwo,map_div,map_div,div_right_comm,div_right_comm (η (posNat a.second))]
  exact ⟨H.div_mem h₁ h₃,H.div_mem h₂ h₃⟩

end Scales

end Pythagorean.Sieve

