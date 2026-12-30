import Pythagorean.PhaseLaw
import Pythagorean.Hull

/-!
# The remaining kernel input for one label action
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter

variable {Y A H G Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι}

/-- A version of the finite-orbit input restricted to a single action.
    It is a hypothesis in the current formalization. -/
def KernelInput (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ L x z t, (¬ Rare u P (relation σ γ R L x z t)) → Nonempty (Hull σ γ R z)

variable [Countable A] [a : MeasurableSpace A] [MeasurableSingletonClass A]
  [CommGroup G] [b : MeasurableSpace G] [MeasurableMul₂ G]
  {U : MeasurableSpace Y} [m : MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {T : Action μ} {L : Finset H} {h : D → Y → H} {F : A → Y → G}

theorem KernelInput.visible (hk : KernelInput σ γ R u P)
    (ht : ∀ q, ∀ᵐ y ∂μ, Near σ γ L q (h q y))
    (hu : U ≤ m) (hinv : T.Invariant U) (he : Invariant.JointlyErgodic T.T μ)
    (h1 : ∀ᵐ y ∂μ, h 1 y = 1)
    (hmul : ∀ q r, ∀ᵐ y ∂μ, h (q*r) y = h r y * h q (T.T r y))
    (l : LineLaw T R h F U) {x z t : A}
    (hr : ¬ Rare u P (relation σ γ R L x z t)) : Visible T (F z) U := by
  obtain ⟨d⟩ := hk L x z t hr
  refine d.visible ht hu hinv he ?_ h1 hmul l.entry l.twist_measurable l.normalized_law
  exact fun q a b => measurableSet_eq_fun (l.label_meas q a) measurable_const

end Pythagorean.Labels

