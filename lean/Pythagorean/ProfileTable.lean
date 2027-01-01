import Pythagorean.PrimeWaveMerge
import Pythagorean.ProfileDescend
import Pythagorean.LocalTable

/-!
# Combining the high factors for one predictable test

The cutoff is independent of the later finite group, of the number of
primes in the period and of the valuation depths.
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Finset Residues PrimeWave Pythagorean.Cube
open scoped Classical

def Above (L : Eight → Lattice) (ε : ℝ) (Y : ℕ) :=
  ∀ p > Y, ∀ [Fact p.Prime] (H : ℕ) [NeZero (p^H)], 0 < H →
    ∀ {G : Type} [CommGroup G] (W : ZMod (p^H) → G) (ψ : Eight → G →* Circle)
      (ξ : Eight → (ZMod p)ˣ →* Circle),
      (∀ i, AgreesOnUnits (scalar W (ψ i)) (ξ i)) →
      Alternative L W ψ ε (loss p)

namespace Chart

variable {F G : Type} [CommGroup F] [CommGroup G] {A : D →* F}
    {ℓ H p K M Y : ℕ} {s t : Finset ℕ} {B : Set ℕ} (C : Chart A s H B)
    {f : F →* G} {W : D →* G} {ψ : Eight → G →* Circle}
    {L : Eight → Lattice} {ε : ℝ}

theorem high_merge (f : F →* G) (W : D →* G)
    (hi : p ∉ t) (he : M = period (insert p t) (K+H))
    (hc : (p^(K+H)).Coprime (period t (K+H))) :
    ∀ n : ℕ, C.highAt f W (insert p t) K M n =
      merge hc (C.factor f W p K) (C.high f W t K) n := by
  intro n
  subst M
  rw [show C.highAt f W (insert p t) K (period (insert p t) (K+H)) n =
        C.high f W (insert p t) K n from rfl,
    C.high_cast,prod_insert hi,merge_cast,C.high_cast]

theorem high_alternative (hy : Above L ε Y) (hl : ℓ.Prime) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1)
    (hψ : ∀ i, Predictable A ((ψ i).comp f))
    (ht : ∀ p ∈ t, p ∈ s ∧ p ≠ ℓ ∧ Y < p) (W : D →* G) (K M : ℕ)
    [NeZero M] (he : M = period t (K+H)) :
    Alternative L (C.highAt f W t K M) ψ ε (∑ p ∈ t, loss p) := by
  induction t using Finset.induction_on generalizing M with
  | empty =>
    simp only [period,prod_empty] at he
    subst M
    simp only [highAt,prod_empty,sum_empty]
    exact Or.inr (Independent.one L G ψ)
  | @insert p t hi ih =>
    obtain ⟨hp,hne,hbig⟩ := ht p (mem_insert_self _ _)
    have hpr := C.prime _ hp
    have ht' := fun q hq => ht q (mem_insert_of_mem hq)
    have hr := fun q hq => C.prime q (ht' q hq).1
    have hc := period_coprime hpr hr hi (K+H) (K+H)
    letI : NeZero (period t (K+H)) := ⟨(period_pos hr _).ne'⟩
    letI : Fact p.Prime := ⟨hpr⟩
    letI : NeZero (p^(K+H)) := ⟨(pow_pos hpr.pos _).ne'⟩
    choose ξ hξ using fun i => C.factor_on_units hl hh hF (hψ i) hp hne W K
    have h₁ := hy p hbig (K+H) (by omega) (C.factor f W p K) ψ ξ hξ
    have h₂ := ih ht' (period t (K+H)) rfl
    have he' : M = p^(K+H) * period t (K+H) := by simp only [he,period,prod_insert hi]
    rw [he'] at he
    subst M
    have hx : C.highAt f W (insert p t) K (p^(K+H) * period t (K+H)) =
        merge hc (C.factor f W p K) (C.high f W t K) := by
      funext x
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:ZMod (p^(K+H) * period t (K+H))) = x :=
        ⟨_,ZMod.natCast_zmod_val _⟩
      exact C.high_merge f W hi he hc n
    rw [hx,sum_insert hi]
    exact h₁.combine h₂ hc

theorem high_bound (hy : Above L ε Y) (hl : ℓ.Prime) (hh : 2 ≤ H)
    (hF : ∀ x : F, ∃ a : ℕ, x^(ℓ^a) = 1)
    (hψ : ∀ i, Predictable A ((ψ i).comp f))
    (ht : ∀ p ∈ t, p ∈ s ∧ p ≠ ℓ ∧ Y < p)
    (he : (∑ p ∈ t, loss p) ≤ ε) (W : D →* G) (K : ℕ) [NeZero (period t (K+H))] :
    ‖defect L (fun i => scalar (C.high f W t K) (ψ i))‖ ≤ ε :=
  (C.high_alternative hy hl hh hF hψ ht W K (period t (K+H)) rfl).bound he

end Chart

end Pythagorean.Profiles

