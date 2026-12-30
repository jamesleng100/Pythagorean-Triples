import Pythagorean.OperatorRange
import Pythagorean.CentralProblem

/-!
# Conditional arithmetic reduction to commuting families of finite defect

The projective and commuting inputs have different conclusions. Only
the latter assert exclusion in positive characteristic or finite
normalized orbits in characteristic zero.
-/

noncomputable section

namespace Pythagorean.Labels

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

def OperatorPrime (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Countable A] (F : D → AddAut A), CommutingOperators F u P →
    ∀ p : ℕ, Nat.Prime p → ∀ x z t, z ≠ 0 → p • x = 0 → p • z = 0 → p • t = 0 →
      Rare u P (operatorEvent F x z t)

def OperatorRational (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Countable A] (F : D → AddAut A), CommutingOperators F u P →
    ∀ x z t, (¬ Rare u P (operatorEvent F x z t)) →
      (∀ n : ℕ, 0 < n → n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0) →
      (operatorRange F z).Finite

variable {A H Λ : Type} [AddCommGroup A] [Countable A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l m : D → H} {x z t : A}

omit [Countable A] in
theorem adjusted_event (hk : CentralKernel σ R) (hx : x ∈ commutingPart R m)
    (hz : z ∈ commutingPart R m) (ht : t ∈ commutingPart R m)
    (hs : ¬ Rare u P (exactEvent R m x z t)) :
    ¬ Rare u P (operatorEvent (fun q => hk.restrict m (m q)) ⟨x,hx⟩ ⟨z,hz⟩ ⟨t,ht⟩) :=
  fun hr => hs (hr.mono fun _ h => Subtype.ext h)

theorem Patch.prime (h : Patch R l x z t) (hc : CentralSystem σ R l u P)
    (hp : OperatorPrime u P) {p : ℕ} (hpr : Nat.Prime p) (hz : z ≠ 0)
    (h₁ : p • x = 0) (h₂ : p • z = 0) (h₃ : p • t = 0) :
    Rare u P (exactEvent R l x z t) := by
  by_contra hs
  obtain ⟨m,ha,hx,hz',ht⟩ := h
  obtain ⟨a,b,hs'⟩ := ha.survives hs
  apply adjusted_event hc.kernel (hc.kernel.stable a hx) (hc.kernel.stable b hz') ht hs'
  refine hp _ (hc.commuting ha) p hpr _ _ _ ?_ ?_ ?_ ?_
  · intro he
    have he' : R b z = 0 := congrArg Subtype.val he
    exact hz ((R b).injective (he'.trans (map_zero _).symm))
  · apply Subtype.ext
    change p • R a x = 0
    rw [← map_nsmul,h₁,map_zero]
  · apply Subtype.ext
    change p • R b z = 0
    rw [← map_nsmul,h₂,map_zero]
  · exact Subtype.ext h₃

theorem Patch.rational (h : Patch R l x z t) (hc : CentralSystem σ R l u P)
    (hop : OperatorRational u P) (hs : ¬ Rare u P (exactEvent R l x z t))
    (hn : ∀ n : ℕ, 0 < n → n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0) :
    (normalizedRange R l z).Finite := by
  obtain ⟨m,ha,hx,hz,ht⟩ := h
  obtain ⟨a,b,hs'⟩ := ha.survives hs
  have h' := adjusted_event hc.kernel (hc.kernel.stable a hx) (hc.kernel.stable b hz) ht hs'
  apply hc.kernel.range_finite (b := b) ha (hb := hc.kernel.stable b hz)
  apply hop _ (hc.commuting ha) _ _ _ h'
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

end Pythagorean.Labels
