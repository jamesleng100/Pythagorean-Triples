import Pythagorean.OrbitDescent
import Pythagorean.LabelExtension

/-!
# The arithmetic problems with finite central kernel image

Both problems concern exact equations with one lift chosen in advance
for each positive rational. The selected lifts need not commute.
-/

noncomputable section

namespace Pythagorean.Labels

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

def CentralPrime (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (R : H →* AddAut A) (l : D → H), CentralSystem σ R l u P →
    ∀ p : ℕ, Nat.Prime p → ∀ x z t, z ≠ 0 → p • x = 0 → p • z = 0 → p • t = 0 →
      Rare u P (exactEvent R l x z t)

def CentralRational (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ] [Countable Λ]
    (σ : H →* Λ) (R : H →* AddAut A) (l : D → H), CentralSystem σ R l u P →
    ∀ x z t, (¬ Rare u P (exactEvent R l x z t)) →
      (∀ n : ℕ, 0 < n → n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0) →
      (normalizedRange R l z).Finite

theorem PrimeProblem.of_central (ha : AtomProblem u P) (hc : CentralPrime u P) :
    PrimeProblem u P := by
  intro A H Λ _ _ _ _ _ σ γ R hk he p hp L x z t hz h₁ h₂ h₃
  by_contra hs
  obtain ⟨l,a,b,_,h⟩ := Surviving.central hs he hk ha
  apply h.exact_survival
  refine hc _ _ _ (h.system hk) p hp _ _ _ ?_ ?_ ?_ ?_
  · intro e
    have h₀ : R b z = 0 := congrArg Subtype.val e
    exact hz ((R b).injective (h₀.trans (map_zero _).symm))
  · apply Subtype.ext
    change p • R a x = 0
    rw [← map_nsmul,h₁,map_zero]
  · apply Subtype.ext
    change p • R b z = 0
    rw [← map_nsmul,h₂,map_zero]
  · exact Subtype.ext h₃

theorem RationalProblem.of_central (ha : AtomProblem u P) (hc : CentralRational u P) :
    RationalProblem u P := by
  intro A H Λ _ _ _ _ _ σ γ R hk he L x z t hs hn
  obtain ⟨l,a,b,hc',h⟩ := hs.central he hk ha
  apply RationalFinite.of_central hk he.onto hc' h
  apply hc _ _ _ (h.system hk) _ _ _ h.exact_survival
  intro n hn'
  obtain ⟨h₁,h₂,h₃⟩ := hn n hn'
  refine ⟨?_,?_,fun e => h₃ (congrArg Subtype.val e)⟩
  · intro e
    have he : n • R a x = 0 := congrArg Subtype.val e
    rw [← map_nsmul] at he
    exact h₁ ((R a).injective (he.trans (map_zero _).symm))
  · intro e
    have he : n • R b z = 0 := congrArg Subtype.val e
    rw [← map_nsmul] at he
    exact h₂ ((R b).injective (he.trans (map_zero _).symm))

theorem KernelProblem.of_central (ha : AtomProblem u P) (hp : CentralPrime u P)
    (hc : CentralRational u P) : KernelProblem u P :=
  KernelProblem.of_rational (PrimeProblem.of_central ha hp) (RationalProblem.of_central ha hc)

end Pythagorean.Labels

namespace Pythagorean

open Labels

theorem partitionRegular_of_central {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
    {w : ℕ → Weights} (hu : RespectsTriangles u P) (hp : PairProperty u P)
    (ha : AtomProblem u P) (h₁ : CentralPrime u P) (h₂ : CentralRational u P)
    (hr : RepresentationProblem w u P) : PartitionRegular :=
  partitionRegular_of_representation hu hp (KernelProblem.of_central ha h₁ h₂) hr

end Pythagorean
