import Pythagorean.PrimaryReduction
import Pythagorean.OperatorProblem

/-!
# The projective and commuting problems imply the finite-orbit theorem

The projective inputs concern finite corrections that make certain
operators commute. In characteristic zero this is required only on
the middle vector after rationalization.
-/

noncomputable section

namespace Pythagorean.Labels

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

def ProjectivePrime (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (R : H →* AddAut A) (l : D → H), CentralSystem σ R l u P →
    ∀ p : ℕ, Nat.Prime p → ∀ x z t, PrimeActive (fun q => R (l q)) u P p x z t →
      FixedPrimary σ R p x → FixedPrimary σ R p z → FixedPrimary σ R p t →
      Patch R l x z t

def ProjectiveRational (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (R : H →* AddAut A) (l : D → H), CentralSystem σ R l u P →
    ∀ x z t, (¬ Rare u P (exactEvent R l x z t)) →
      (∀ n : ℕ, 0 < n → n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0) → RationalPatch R l z

theorem CentralPrime.of_projective (hv : ProjectivePrime u P) (ho : OperatorPrime u P) :
    CentralPrime u P := by
  intro A H Λ _ _ _ _ _ σ R l hc p hp x z t hz hx hz' ht
  by_contra hn
  obtain ⟨a,b,c,h,hb⟩ := hc.fix_primary (x := x) (z := z) (t := t) hp ⟨hz,hx,hz',ht,hn⟩
  obtain ⟨ha,hd⟩ := hc.fixed_all h hb
  have hv' := hv σ R l hc p hp a b c h ha hb hd
  exact h.active (hv'.prime hc ho hp h.ne h.first h.middle h.third)

theorem CentralRational.of_projective (hp : CentralPrime u P)
    (hv : ProjectiveRational u P) (ho : OperatorRational u P) : CentralRational u P := by
  intro A H Λ _ _ _ _ _ σ R l hc x z t hs hn
  have hv' := hv σ R l hc x z t hs hn
  exact (hv'.integral (x := x) (t := t) hc hs hp).rational hc ho hs hn

theorem KernelProblem.of_projective (ha : AtomProblem u P)
    (hp : ProjectivePrime u P) (hq : ProjectiveRational u P)
    (ho : OperatorPrime u P) (hor : OperatorRational u P) : KernelProblem u P := by
  have hc : CentralPrime u P := CentralPrime.of_projective hp ho
  have hr : CentralRational u P := CentralRational.of_projective hc hq hor
  intro A H Λ _ _ _ _ _ σ γ R hk he
  exact KernelProblem.of_central ha hc hr σ γ R hk he

end Pythagorean.Labels

namespace Pythagorean

open Labels

theorem partitionRegular_of_operators {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
    {w : ℕ → Weights} (hu : RespectsTriangles u P) (hp : PairProperty u P)
    (ha : AtomProblem u P) (hv : ProjectivePrime u P) (hq : ProjectiveRational u P)
    (h₁ : OperatorPrime u P) (h₂ : OperatorRational u P)
    (hr : RepresentationProblem w u P) : PartitionRegular :=
  partitionRegular_of_representation hu hp (KernelProblem.of_projective ha hv hq h₁ h₂) hr

end Pythagorean
