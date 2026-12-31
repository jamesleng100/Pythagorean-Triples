import Pythagorean.PrincipalSignals

/-!
# Applying the scalar Fourier problem in the two characteristics
-/

noncomputable section

namespace Pythagorean.Principal

open Filter Gaussian

theorem fixed_of_fourier {p : ℕ} {S : Set Scheme} (h : FourierProfile p)
    (hs : ∀ [Fact p.Prime], S ⊆ models (ZMod p))
    (ht : ∀ (P : Ultrafilter ℕ) (T : ℕ → Scheme) (k : ℕ → ℕ), (∀ n, T n ∈ S) →
      ∀ (F : Type) [CommGroup F] [Finite F] (f : ∀ i, F →* (T i).LabelsAt (k i)) (u : ℕ → F),
      FixedPrimes P T k f u → ∀ x : F, ∃ a : ℕ, x^(p^a) = 1) :
    FixedProfiles S := by
  intro L hL δ η ρ hd he hr
  obtain ⟨B,b,hB⟩ := h L hL δ η ρ hd he hr
  refine ⟨B,p^b,?_⟩
  intro P N T k hn hl hT _ F _ _ f u hfu
  obtain ⟨C,hC,hc⟩ := hB P N hn hl (fun i => (T i).LabelsAt (k i))
    (fun i => (T i).project (k i)) F (ht P T k hT F f u hfu) f u hfu.1 hfu.2
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with i hi
  obtain ⟨E,hE⟩ := hi
  exact ⟨_,signals_control (p := p) (T := T i) (k := k i) (by intro hprime; exact hs (hT i)) hd hr.le E hE⟩

theorem rational_profiles (h : FourierProfile 1) : Profiles (models ℚ) := by
  apply profiles_of_fixed
  refine fixed_of_fourier h ?_ ?_
  · intro hp
    exact (Nat.not_prime_one hp.out).elim
  intro P T k ht F _ _ f u hu x
  exact ⟨0,by simp [rational_limits hu ht x]⟩

theorem prime_profiles {p : ℕ} [Fact p.Prime] (h : FourierProfile p) :
    Profiles (models (ZMod p)) := by
  apply profiles_of_fixed
  refine fixed_of_fourier h (by intro hp; exact Set.Subset.rfl) ?_
  intro P T k ht F _ _ f u hu x
  exact prime_limits hu ht x

end Pythagorean.Principal

