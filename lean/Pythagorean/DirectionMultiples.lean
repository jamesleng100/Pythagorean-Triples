import Pythagorean.AdditionDirection

/-!
# Passing from independent additions to multiples on one line
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

open Set Filter

variable {E : Type} [Field E] {k : Subfield E}
    {p C : ℕ} [Fact p.Prime] [CharP E p] (d : AxisSystem k p C) {u v : Axis}

theorem A_multiple (u : Axis) (n : ℕ) : d.A (n • u) ≤ d.A u := by
  induction n with
  | zero =>
    rw [zero_smul]
    apply closure_mono
    rw [d.zero]
    exact empty_subset _
  | succ n ih =>
    rw [succ_nsmul]
    refine (d.algebraic_add _ _).trans (closure_le ?_)
    exact union_subset (fun _ h => closureOver_mem.mp (ih (closure_subset h))) subset_acl

variable [IsAlgClosed E] [IsAlgClosed k]

theorem P_steps (h : Lin2 u v) (n : ℕ) :
    d.P (n • u+v) ≤ sc (d.P u) (d.P v) := by
  induction n with
  | zero => simpa only [zero_smul,zero_add] using (sc_right (A := d.P u) (B := d.P v))
  | succ n ih =>
    rw [succ_nsmul',add_assoc]
    exact (d.P_add (h.step n)).trans (sc_le (sc_closed _ _) sc_left ih)

theorem P_multiple (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) : d.P (n • u) ≤ d.P u := by
  obtain ⟨v,h⟩ := (generic_pair hu).exists
  have ht := d.P_add (h.mul_left hn).add_left.neg_right
  rw [add_neg_cancel_right,d.P_neg] at ht
  have hs : d.P (n • u) ≤ sc (d.P u) (d.A v).toSubfield :=
    ht.trans ((sc_le (sc_closed _ _) (d.P_steps h n) sc_right).trans (sc_mono le_rfl (d.P_A v)))
  intro x hx
  have ha : x ∈ d.A u := d.A_multiple u n (d.P_A _ hx)
  exact (d.P_closed u).le
    (sep_descent (d.pair h) (fun a => d.base_P u a.property) (d.P_A u) ha (hs hx))

end Pythagorean.Faces.AxisSystem

