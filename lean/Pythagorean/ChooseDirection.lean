import Pythagorean.AxisSystem
import Pythagorean.LeastDirection

/-!
# Adjusted fields for the Frobenius argument

Apply a common Frobenius power to all fields in the paper's inclusion.
This makes the upper field B itself and the lower field B to the power
p^(2C). The generic test uses the p^C-th powers of the target field.
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

open Set Filter

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] (d : AxisSystem k p C)

def tests (u : Axis) : FieldTests p k Axis where
  f := directions
  A := d.A u
  H := d.A
  X := fun v => (d.shifted (u+v) : Set E)
  L := d.lower u
  U := d.B u
  base := (powered_closed p (C+C) k).symm.le.trans (powered_mono (d.base_B u))
  finite := finite_over_powers p (C+C) (d.finite u) rfl
  upper := d.B_A u
  pure := d.pure_lower u
  closed := sep_sep _
  ac := closureOver_ac k _
  aux := Eventually.of_forall fun v => closureOver_ac k (d.Z v)
  disjoint := d.generic_disjoint u
  pass := Eventually.of_forall fun v _ h =>
    sc_mono le_rfl (d.B_A v) (d.sum_delay u v h)

def P (u : Axis) := (d.tests u).exists_least.choose

theorem least (u : Axis) : (d.tests u).Least (d.P u) := (d.tests u).exists_least.choose_spec

theorem lower_P (u : Axis) : d.lower u ≤ d.P u := (d.least u).lower
theorem P_B (u : Axis) : d.P u ≤ d.B u := (d.least u).upper
theorem P_A (u : Axis) : d.P u ≤ (d.A u).toSubfield := (d.P_B u).trans (d.B_A u)
theorem base_P (u : Axis) : k ≤ d.P u := (d.tests u).base.trans (d.lower_P u)
theorem P_closed (u : Axis) : sep (d.P u) = d.P u := (d.least u).closed
theorem P_pure (u : Axis) : Pure p (d.P u) (d.A u) := (d.pure_lower u).mono (d.lower_P u)

theorem generic_add (u : Axis) :
    ∀ᶠ v in directions, d.shifted (u+v) ≤ sc (d.P u) (d.A v).toSubfield :=
  (show ∀ᶠ v in directions, (d.shifted (u+v) : Set E) ⊆ sc (d.P u) (d.A v).toSubfield
    from (d.least u).good).mono fun _ h _ hx => h hx

theorem P_le_neg (u : Axis) : d.P u ≤ d.P (-u) := by
  apply (d.least u).least (d.A u) _ le_rfl (d.generic_disjoint u)
  · have h := d.lower_P (-u)
    unfold lower at h
    rw [d.B_neg] at h
    exact h
  · rw [← d.A_neg u]
    exact d.P_A _
  · rw [← d.A_neg u]
    exact d.P_pure _
  · exact d.P_closed _
  change ∀ᶠ v in directions, (d.shifted (u+v) : Set E) ⊆ sc (d.P (-u)) (d.A v).toSubfield
  filter_upwards [directions_neg.eventually (d.generic_add (-u))] with v hv
  change d.shifted (-u + -v) ≤ sc (d.P (-u)) (d.A (-v)).toSubfield at hv
  unfold shifted at hv
  rw [← neg_add,d.B_neg,d.A_neg] at hv
  exact fun _ hx => hv hx

theorem P_neg (u : Axis) : d.P (-u) = d.P u := by
  exact le_antisymm (by simpa using d.P_le_neg (-u)) (d.P_le_neg u)

end Pythagorean.Faces.AxisSystem

