import Pythagorean.LawApproximation

/-! # Specialization to ordinary sequences and the ratio of the two legs -/

noncomputable section

namespace Pythagorean.Relative

open Filter Set MeasureTheory MeasurableSpace

variable {X I : Type} {W Z : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {S : Action μ} {w : ℕ → Weights}
  {A B : Set X}

def ordinaryFamily (w : ℕ → Weights) : Family ℕ where
  u := w
  lim := atTop
  r := legRatio

def Approximable (S : Action μ) (w : ℕ → Weights) (W : MeasurableSpace X)
    (A : Set X) : Prop :=
  letI : MeasurableSpace X := m
  Family.Approximable S (ordinaryFamily w) W A

omit [IsProbabilityMeasure μ] in
theorem Approximable.of_base (hW : W ≤ m) (hi : S.Invariant W) (ha : MeasurableSet[W] A) :
    Approximable S w W A :=
  Family.Approximable.of_base (w := ordinaryFamily w) hW hi ha

omit [IsProbabilityMeasure μ] in
theorem Approximable.mono (ha : Approximable S w W A)
    (hle : W ≤ Z) : Approximable S w Z A :=
  Family.Approximable.mono (w := ordinaryFamily w) ha hle

theorem Approximable.inter (ha : Approximable S w W A) (hb : Approximable S w W B) :
    Approximable S w W (A ∩ B) :=
  Family.Approximable.inter (w := ordinaryFamily w) ha hb

omit [IsProbabilityMeasure μ] in
theorem Approximable.translate (ha : Approximable S w W A)
    (hW : W ≤ m) (hi : S.Invariant W) (q : D) :
    Approximable S w W (S.T q ⁻¹' A) :=
  Family.Approximable.translate (w := ordinaryFamily w) ha hW hi q

end Pythagorean.Relative
