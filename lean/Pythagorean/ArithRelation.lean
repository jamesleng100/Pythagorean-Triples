import Pythagorean.Action
import Pythagorean.LabelGroup
import Pythagorean.ApproximateSets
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

variable {Y A H G Λ ι : Type} [AddCommGroup A] [Group H] [Group Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι}

def Near (σ : H →* Λ) (γ : D → Λ) (L : Finset H) (q : D) (g : H) : Prop :=
  ∃ e ∈ L, σ g = σ e * γ q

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


end Labels

end Pythagorean

