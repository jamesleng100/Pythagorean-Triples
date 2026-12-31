import Pythagorean.FiniteUniform
import Pythagorean.PrimeProfile

/-!
# Finite-order scalar cancellation gives the countable exceptional spectrum
-/

noncomputable section

namespace Pythagorean.Spectrum

open Filter Recovery Pythagorean.Spectrum.Polynomial
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

theorem prime_faithful {p : ℕ} [NeZero p] (hp : p.Prime)
    {χ : Cyclic p →* Circle} (hχ : χ ≠ 1) : Function.Injective χ := by
  have hcard : Nat.card (Cyclic p) = p := by
    change Nat.card (Multiplicative (ZMod p)) = p
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (show Multiplicative (ZMod p) ≃ ZMod p from
      ⟨Multiplicative.toAdd,Multiplicative.ofAdd,fun _ => rfl,fun _ => rfl⟩)).trans (ZMod.card p)
  have : Fact (Nat.card (Cyclic p)).Prime := ⟨hcard.symm ▸ hp⟩
  rcases χ.ker.eq_bot_or_eq_top_of_prime_card with he | he
  · exact (MonoidHom.ker_eq_bot_iff _).mp he
  · exfalso
    exact hχ (MonoidHom.ext fun x => show χ x = 1 from
      (show x ∈ χ.ker from he.symm ▸ Subgroup.mem_top _))

def TorsionLimit (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ χ : D →* Circle, (Set.range χ).Finite → ¬PeriodicPrimes χ →
    Tendsto (fun i => (average (u i) legTwo).symbol (asFreq χ)) P (𝓝 0)

theorem TorsionLimit.rigid (h : TorsionLimit u P) : RigidSecond u P := by
  intro p hp _
  refine (countable_profiles (Cyclic p)).mono ?_
  intro η hη
  by_contra hn
  apply hη
  apply uniform_of_vanishing
  intro χ hχ
  refine h (χ.comp η) ((Set.finite_range χ).subset ?_) ?_
  · rintro _ ⟨q,rfl⟩
    exact ⟨η q,rfl⟩
  · exact fun he => hn (he.pullback (prime_faithful hp hχ))

end Pythagorean.Spectrum
