import Pythagorean.LawPreservation
import Pythagorean.CopyFactor

/-!
# Keeping a second coordinate while enlarging the base

For each ordered pair, include the entire second coordinate before
applying preservation to the first. Monotonicity then allows restriction
to the enlargement of the original base joined with that coordinate.
-/

noncomputable section

namespace Pythagorean.Relative

open Filter MeasureTheory Spectrum

variable {ι X Y Z : Type} {U : MeasurableSpace X} {V W : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y] [k : MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {π : Y → X}
  {T : Action μ} {S : Action ν} {w : Family ι}

namespace Family

theorem over_mono (h : V ≤ W) : above S w V ≤ above S w W := by
  apply le_sInf
  intro M hM
  let _ : MeasurableSpace Y := n
  exact over_le (h.trans hM.1) hM.2

theorem joint_over_le (σ : Y → Z) :
    joint (above S w V) k σ ≤ above S w (joint V k σ) := by
  have hv : above S w V ≤ above S w (joint V k σ) := over_mono (base_le V k σ)
  have hh : Measurable[above S w (joint V k σ),k] σ :=
    (measurable_proj V k σ).mono le_over le_rfl
  exact joint_le (m := above S w (joint V k σ)) hv le_rfl hh

end Family

theorem PreservesLaw.restrict_base (h : PreservesLaw ν μ π W U) (hv : V ≤ W) :
    PreservesLaw ν μ π V U :=
  fun f hf hz A ha => h f hf hz A (hv _ ha)

theorem action_joint {η : Measure Z} {R : Action η} {σ : Y → Z}
    (hi : S.Invariant V) (he : ∀ q y, σ (S.T q y) = R.T q (σ y)) :
    S.Invariant (joint V k σ) := by
  intro q
  have hq : Measurable[joint V k σ,V] (S.T q) :=
    fun A ha => base_le V k σ _ (hi q A ha)
  have ht : Measurable[joint V k σ,k] (σ ∘ S.T q) := by
    rw [show σ ∘ S.T q = R.T q ∘ σ from funext (he q)]
    exact (R.preserves q).measurable.comp (measurable_proj V k σ)
  exact fun _ ha => (measurable_joint hq ht) ha

theorem PreservesLaw.enlarge_joint [StandardBorelSpace X]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {η : Measure Z} {R : Action η} {σ : Y → Z} (h : PreservesLaw ν μ π (joint V k σ) U)
    (hc : Family.ClosedFactor T w U) (hs : ScalarLimit w.u w.lim w.r)
    (hp : MeasurePreserving π ν μ) (he : ∀ q, ∀ᵐ y ∂ν, π (S.T q y) = T.T q (π y))
    (hv : V ≤ n) (hi : S.Invariant V)
    (hm : Measurable σ) (hq : ∀ q y, σ (S.T q y) = R.T q (σ y)) :
    PreservesLaw ν μ π (joint (Family.above S w V) k σ) U :=
  (h.enlarge hc hs hp he (joint_le hv le_rfl hm) (action_joint hi hq)).restrict_base
    (Family.joint_over_le σ)

end Pythagorean.Relative

