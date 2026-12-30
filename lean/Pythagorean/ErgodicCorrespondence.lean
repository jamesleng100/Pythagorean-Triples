import Pythagorean.Correspondence
import Pythagorean.Ergodic

/-!
# The ergodic reduction for the integer problem

Only recurrence on compact metrizable ergodic systems with continuous finite
colourings is needed. In particular the argument does not require transferring
a quantitative liminf through ergodic decomposition.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory

def CompactErgodicRecurrence (r : ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Action μ), (∀ a, Continuous (S.T a)) → Invariant.JointlyErgodic S.T μ →
    ∀ C : X → Fin r, Continuous C → ∃ p : Param, 0 < μ (S.hit C p)

theorem colouring_of_ergodic {r : ℕ} (h : CompactErgodicRecurrence r)
    (c : ℕ → Fin r) : HasTriple c := by
  by_contra hc
  let : Nonempty (avoiding r) := (avoiding_nonempty hc).to_subtype
  obtain ⟨μ,hμ,he⟩ := Invariant.exists_ergodic_invariant (Shift.shift (r := r))
    Shift.continuous_shift Shift.shift_commute
  obtain ⟨p, hp⟩ := h (μ : Measure (avoiding r)) (Shift.action hμ)
    Shift.continuous_shift he Shift.colour Shift.continuous_colour
  simp only [Shift.hit_empty, measure_empty, lt_self_iff_false] at hp

theorem ergodic_iff_recurrence (r : ℕ) : CompactErgodicRecurrence r ↔ Recurrence r := by
  refine ⟨fun h => (recurrence_iff r).mpr (colouring_of_ergodic h), ?_⟩
  intro h X _ _ _ _ _ μ _ S _ _ C hC
  exact h μ S C hC.measurable

theorem partitionRegular_iff_ergodic : PartitionRegular ↔ ∀ r, CompactErgodicRecurrence r :=
  partitionRegular_iff_recurrence.trans (forall_congr' fun r => (ergodic_iff_recurrence r).symm)

end Pythagorean

