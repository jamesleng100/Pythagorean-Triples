import Pythagorean.CodeCatalogue
import Pythagorean.CodeSample

/-!
# Intrinsic occurrence and the common list

A name occurs at a base point if its membership event in the
appropriate draw has positive probability. The union over all
orders takes care of all three positions at once.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

theorem meet_positive {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} {p q : Y → Prop}
    (hp : ¬ ∀ᵐ y ∂ρ, ¬ p y) (hq : ∀ᵐ y ∂ρ, q y) : ∃ y, p y ∧ q y := by
  by_contra h
  exact hp (hq.mono fun y hy he => h ⟨y,he,hy⟩)

theorem positive_at_draw {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) (p : Y → Prop) :
    ∀ᵐ y ∂ρ, p y → ¬ ∀ᵐ z ∂ρ, ¬ p z := by
  by_cases h : ∀ᵐ z ∂ρ, ¬ p z
  · exact h.mono fun _ hy he => (hy he).elim
  exact Eventually.of_forall fun _ _ => h

namespace Catalogue

variable (F : Catalogue A P)

def occurs (a : Components.Order) (x : A.X) (c : Name) : Prop :=
  ¬ ∀ᵐ y ∂drawLaw A P a.i x, ¬ F.available a y c

def common (x : A.X) (c : Name) : Prop := ∃ a, F.occurs a x c

theorem occurs_meas {Y : Type} [MeasurableSpace Y] {u : Y → A.X} {c : Y → Name}
    (a : Components.Order) (hu : Measurable u) (hc : Measurable c) :
    MeasurableSet {y | F.occurs a (u y) (c y)} :=
  (ae_meas (ν := fun y => drawLaw A P a.i (u y)) ((drawLaw A P a.i).measurable.comp hu)
    (p := fun y t => ¬ F.available a t (c y))
    (F.available_meas a measurable_snd (hc.comp measurable_fst)).compl).compl

theorem common_meas {Y : Type} [MeasurableSpace Y] {u : Y → A.X} {c : Y → Name}
    (hu : Measurable u) (hc : Measurable c) :
    MeasurableSet {y | F.common (u y) (c y)} :=
  some_meas (p := fun y a => F.occurs a (u y) (c y)) fun a => F.occurs_meas a hu hc

theorem common_of_same {x x' : A.X} {c : Name}
    (h : ∀ i, drawLaw A P i x' = drawLaw A P i x) (hc : F.common x c) : F.common x' c := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a,?_⟩
  unfold occurs
  rw [h]
  exact ha

theorem same_state (A : System) (P : Ultrafilter Five) (i : Position) :
    ∀ᵐ x ∂A.μ, ∀ᵐ y ∂drawLaw A P i x, states A y i = state A x :=
  slot_same A.closed.1 (i.marginal (A.triple P)) (K := state A)
    (fun _ h => mass_meas A.closed.1 (sample_meas h))

theorem same_draws (A : System) (P : Ultrafilter Five) (i : Position) :
    ∀ᵐ x ∂A.μ, ∀ᵐ y ∂drawLaw A P i x, ∀ k, drawLaw A P k (i.view y) = drawLaw A P k x := by
  have he (k : Position) : ∀ᵐ x ∂A.μ, ∀ᵐ y ∂drawLaw A P i x,
      drawLaw A P k (i.view y) = drawLaw A P k x :=
    slot_same A.closed.1 (i.marginal (A.triple P)) (K := drawLaw A P k)
      (fun _ h => slot_mass A.closed.1 (A.triple P).law k (sample_meas h))
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact ae_all_iff.mpr hx

end Catalogue
end Pythagorean.Codes

