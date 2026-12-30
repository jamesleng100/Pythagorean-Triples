import Pythagorean.Fibres
import Pythagorean.Ordering
import Pythagorean.Transport

/-!
# Synchronizing phase lists on the ordered relative copy
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter Transport TopologicalSpace

variable {Y R G : Type*} {U : MeasurableSpace Y} [n : MeasurableSpace Y]
  [m : MeasurableSpace R] [CommGroup G] [b : MeasurableSpace G] {s : ℕ}
  {μ : Measure Y} {η : Measure R} {T : Action μ} {S : Action η}
  {π : R → Y}

/-- Permutations and twists of a single list over the old base. -/
structure SquareList (T : Action μ) (φ : Y → Tuple s G) (τ : ℕ → Y → Equiv.Perm (Fin s))
    (c : ℕ → Y → Tuple s G) (U : MeasurableSpace Y) : Prop where
  permutation : ∀ k, Measurable[U, inferInstance] (fun y i => τ k y i)
  twist : ∀ k, Measurable[U, inferInstance] (c k)
  law : letI : MeasurableSpace Y := n
        ∀ k : ℕ, 0 < k → ∀ᵐ y ∂μ, ∀ j, φ (T.T (posNat k) y) (τ k y j) =
    c k y j * φ y j ^ (k^2)

variable [TopologicalSpace G] [SecondCountableTopology G] [T1Space G] [BorelSpace G]
  [StandardBorelSpace Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  {φ : Y → Tuple s G} {τ : ℕ → Y → Equiv.Perm (Fin s)} {c : ℕ → Y → Tuple s G}

theorem SquareList.linked (h : SquareList T φ τ c U)
    (p : Copy.Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w))
    {o : R → Equiv.Perm (Fin s)}
    (ho : ∀ k : ℕ, 0 < k → ∀ᵐ w ∂η, ∀ j, o (S.T (posNat k) w) j = τ k (π w) (o w j)) :
    Linked (p.action hi he) (φ ∘ Prod.snd) (φ ∘ π ∘ Prod.fst) (o ∘ Prod.fst) := by
  intro k hk
  have h1 : ∀ᵐ t ∂p.law, ∀ j, o (S.T (posNat k) t.1) j = τ k (π t.1) (o t.1 j) :=
    p.first.quasiMeasurePreserving.ae (ho k hk)
  have h2 : ∀ᵐ t ∂p.law, ∀ j, φ (T.T (posNat k) t.2) (τ k t.2 j) =
      c k t.2 j * φ t.2 j ^ (k^2) :=
    p.second.quasiMeasurePreserving.ae (h.law k hk)
  have h3 : ∀ᵐ t ∂p.law, ∀ j, φ (π (S.T (posNat k) t.1)) (τ k (π t.1) j) =
      c k (π t.1) j * φ (π t.1) j ^ (k^2) := by
    filter_upwards [p.first.quasiMeasurePreserving.ae (he (posNat k)),
      p.first.quasiMeasurePreserving.ae (p.proj.quasiMeasurePreserving.ae (h.law k hk))]
      with t ht hw j
    rw [ht]
    exact hw j
  filter_upwards [h1,h2,h3,p.same_code (h.permutation k), p.same_code (h.twist k)]
    with t ht ho' hw hτ hc
  refine ⟨τ k (π t.1), c k (π t.1), ht, ?_, hw⟩
  intro j
  have ht' : τ k t.2 j = τ k (π t.1) j := congrFun hτ j
  change φ (T.T (posNat k) t.2) (τ k (π t.1) j) = c k (π t.1) j * φ t.2 j ^ (k^2)
  rw [← ht', ho', hc]

end Pythagorean

