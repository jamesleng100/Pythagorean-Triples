import Pythagorean.Action
import Pythagorean.Invariant

/-!
# Correspondence principle for the partition problem

This is the last step of the paper. An avoiding colouring gives a compact
system with zero monochromatic probability for every parametrized triple.
The other direction uses the uniform finite shape bound.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set

namespace Shift

variable {r : ℕ}

def action {μ : Measure (avoiding r)}
    (h : ∀ a, MeasurePreserving (shift (r := r) a) μ μ) : Action μ where
  T := shift
  preserves := h
  one x := by
    apply Subtype.ext
    funext t
    change x.val (1 * t) = x.val t
    rw [one_mul]
  mul a b x := by
    apply Subtype.ext
    funext t
    change x.val (a.val * b.val * t) = x.val (b.val * (a.val * t))
    rw [mul_comm a.val, mul_assoc]

theorem hit_empty {μ : Measure (avoiding r)}
    (h : ∀ a, MeasurePreserving (shift (r := r) a) μ μ) (p : Param) :
    (action h).hit colour p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w hw
  apply no_return w p
  simpa only [Action.hit, mem_ofPred_eq, Same, Action.orbit, action, posNat,
    dif_pos p.first_pos, dif_pos p.second_pos, dif_pos p.third_pos] using hw

end Shift

/-- Ergodicity is not needed to build the correspondence. -/
theorem colouring_of_recurrence {r : ℕ} (h : Recurrence r) (c : ℕ → Fin r) :
    HasTriple c := by
  by_contra hc
  letI : Nonempty (avoiding r) := (avoiding_nonempty hc).to_subtype
  obtain ⟨μ,hμ⟩ := Invariant.exists_common_invariant (Shift.shift (r := r))
    Shift.continuous_shift Shift.shift_commute
  obtain ⟨p, hp⟩ := h (μ : Measure (avoiding r)) (Shift.action hμ) Shift.colour
    Shift.continuous_colour.measurable
  simp only [Shift.hit_empty, measure_empty, lt_self_iff_false] at hp

theorem recurrence_iff (r : ℕ) : Recurrence r ↔ ∀ c : ℕ → Fin r, HasTriple c :=
  ⟨colouring_of_recurrence, fun h => (uniformShapes_of_colouring h).recurrence⟩

theorem uniformShapes_iff (r : ℕ) : UniformShapes r ↔ Recurrence r :=
  ⟨UniformShapes.recurrence, fun h => uniformShapes_of_colouring (colouring_of_recurrence h)⟩

theorem partitionRegular_iff_recurrence : PartitionRegular ↔ ∀ r, Recurrence r :=
  forall_congr' fun r => (recurrence_iff r).symm

end Pythagorean

