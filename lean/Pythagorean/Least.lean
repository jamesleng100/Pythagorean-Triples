import Pythagorean.LawLeast
import Pythagorean.ApproximateSets

/-!
# The least factor closed under relative approximation
-/

noncomputable section

namespace Pythagorean.Relative

open Set MeasureTheory MeasurableSpace

variable {X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} {S : Action μ} {w : ℕ → Weights}

def ClosedFactor (S : Action μ) (w : ℕ → Weights) (W : MeasurableSpace X) : Prop :=
  letI : MeasurableSpace X := m
  W ≤ m ∧ S.Invariant W ∧ ∀ A, Approximable S w W A → MeasurableSet[W] A

abbrev least (S : Action μ) (w : ℕ → Weights) : MeasurableSpace X :=
  sInf {W | ClosedFactor (m := m) S w W}

theorem least_le (h : ClosedFactor S w W) : least S w ≤ W := sInf_le h

theorem least_closed (S : Action μ) (w : ℕ → Weights) : ClosedFactor S w (least S w) :=
  Family.least_closed S (ordinaryFamily w)

/-- A generated enlargement need not itself be closed under approximation. -/
abbrev enlarge (S : Action μ) (w : ℕ → Weights) (W : MeasurableSpace X) : MeasurableSpace X :=
  generateFrom {A | Approximable (m := m) S w W A}

theorem le_enlarge (hW : W ≤ m) (hi : S.Invariant W) : W ≤ enlarge S w W :=
  fun _ h => measurableSet_generateFrom (Approximable.of_base hW hi h)

theorem enlarge_le (S : Action μ) (w : ℕ → Weights) (W : MeasurableSpace X) :
    enlarge (m := m) S w W ≤ m :=
  generateFrom_le fun _ ha => (show Approximable (m := m) S w W _ from ha).1

theorem enlarge_invariant (hW : W ≤ m) (hi : S.Invariant W) :
    S.Invariant (enlarge S w W) :=
  Family.enlarge_invariant (w := ordinaryFamily w) hW hi

theorem approximable_pi [IsProbabilityMeasure μ] (S : Action μ) (w : ℕ → Weights)
    (W : MeasurableSpace X) : IsPiSystem {A | Approximable (m := m) S w W A} :=
  by
    letI : MeasurableSpace X := m
    exact Family.approximable_pi (m := m) S (ordinaryFamily w) W

end Pythagorean.Relative
