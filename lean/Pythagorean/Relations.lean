import Pythagorean.PhaseLaw
import Pythagorean.Rare

/-!
# The arithmetic relation at three fixed labels

The group elements are witnesses at a single actual shape. The relation
uses the two ratios with the hypotenuse in the denominator. The third
ratio is needed in the escape conditions of the finite-orbit problem.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter

def legOne (p : Param) : D := posNat p.first / posNat p.third
def legTwo (p : Param) : D := posNat p.second / posNat p.third

theorem legOne_div_legTwo (p : Param) :
    legOne p / legTwo p = posNat p.first / posNat p.second := by
  unfold legOne legTwo
  exact div_div_div_cancel_right _ _ _

namespace Labels

variable {Y A H G Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι}

def relation (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (L : Finset H) (x z t : A) : Set Param :=
  {p | ∃ g k, Near σ γ L (legOne p) g ∧ Near σ γ L (legTwo p) k ∧
    R g x + R k z + t = 0}

def escapes (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (u : ι → Weights) (P : Ultrafilter ι) (r : Param → D) : Prop :=
  ∀ x : A, x ≠ 0 → ∀ z : A, Rare u P {p | ∃ g, σ g = γ (r p) ∧ R g x = z}

def FiniteDefect (γ : D → Λ) : Prop :=
  ∃ L : Finset Λ, ∀ q r, ∃ e ∈ L, γ (q*r) = γ q * γ r * e

def SmallKernel (σ : H →* Λ) (R : H →* AddAut A) : Prop :=
  ∀ x : A, ∃ B : Finset A, ∀ g, σ g = 1 → R g x ∈ B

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

end Labels

end Pythagorean
