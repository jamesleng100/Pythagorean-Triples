import Pythagorean.ExtendSeparable
import Pythagorean.DirectionMultiples

/-!
# Prescribing a derivation on one field and zero on the others
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] {f : E → E}

set_option maxHeartbeats 1300000 in
theorem extend_by_zero (p : ℕ) [Fact p.Prime] [CharP E p]
    {A H : IntermediateField k E} {P Q : Subfield E}
    (hd : A.LinearDisjoint H) (hp : k ≤ P) (hq : k ≤ Q)
    (ha : P ≤ A.toSubfield) (hb : Q ≤ H.toSubfield) (h : DifferentialOn P f) :
    ∃ g : E → E, DifferentialOn (sc P Q) g ∧ (∀ x ∈ P, g x = f x) ∧ Kills Q g := by
  have hk : Kills k f :=
    (h.mono hp).kills_powered (p := p) |>.mono (powered_closed p 1 k).symm.le
  have hh : (Subfield.extendScalars hp).LinearDisjoint (Subfield.extendScalars hq) :=
    hd.of_le (fun _ h => ha h) (fun _ h => hb h)
  exact extend_sc p hh h hk (DifferentialOn.zero Q) (fun _ _ => rfl)

namespace AxisSystem

variable [IsAlgClosed E] (d : AxisSystem k p C) {a b c : Axis}

theorem extend_pair (hi : Lin2 a b) (h : DifferentialOn (d.P a) f) :
    ∃ g : E → E, DifferentialOn (sc (d.P a) (d.P b)) g ∧
      (∀ x ∈ d.P a, g x = f x) ∧ Kills (d.P b) g :=
  extend_by_zero p (d.pair hi) (d.base_P a) (d.base_P b) (d.P_A a) (d.P_A b) h

theorem extend_third (hi : Lin3 a b c) (h : DifferentialOn (sc (d.P a) (d.P b)) f) :
    ∃ g : E → E, DifferentialOn (sc (sc (d.P a) (d.P b)) (d.P c)) g ∧
      (∀ x ∈ sc (d.P a) (d.P b), g x = f x) ∧ Kills (d.P c) g :=
  extend_by_zero p (d.triple hi) ((d.base_P a).trans sc_left) (d.base_P c)
    (d.P_sc_upper a b) (d.P_A c) h

theorem sc_diagonal (h : Lin2 a b) :
    sc (d.P a) (d.P (a+b)) = sc (d.P a) (d.P b) := by
  have hb := d.P_add h.add_right.symm.neg_right
  rw [d.P_neg,show a+b+ -a = b by abel] at hb
  exact le_antisymm (sc_le (sc_closed _ _) sc_left (d.P_add h))
    (sc_le (sc_closed _ _) sc_left (hb.trans_eq (sc_comm _ _)))

end AxisSystem

end Pythagorean.Faces

