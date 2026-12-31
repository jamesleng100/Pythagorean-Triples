import Pythagorean.ExtendSeparable
import Pythagorean.DirectionMultiples

/-!
# Prescribing a derivation on one field and zero on the others
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] {f : E → E}

theorem kill_base (p : ℕ) [Fact p.Prime] [CharP E p]
    {P : Subfield E} (hp : k ≤ P) (h : DifferentialOn P f) : Kills k f :=
  (h.mono hp).kills_powered (p := p) |>.mono (powered_closed p 1 k).symm.le

theorem extend_on_intermediate (p : ℕ) [Fact p.Prime] [CharP E p]
    {U V : IntermediateField k E} (hd : U.LinearDisjoint V)
    (h : DifferentialOn U.toSubfield f) :
    ∃ g : E → E, DifferentialOn (sc U.toSubfield V.toSubfield) g ∧
      (∀ x ∈ U.toSubfield, g x = f x) ∧ Kills V.toSubfield g := by
  have hk : k ≤ U.toSubfield := fun x hx => U.algebraMap_mem ⟨x,hx⟩
  obtain ⟨g,hg,h₁,h₂⟩ := extend_sc (U := U) (V := V) (d := f) (e := 0) p hd h
    (kill_base p hk h) (DifferentialOn.zero _) (fun _ _ => rfl)
  exact ⟨g,hg,fun _ hx => h₁ _ hx,fun _ hx => h₂ _ hx⟩

omit [IsAlgClosed k] in
theorem underlying_field {P : Subfield E} (hp : k ≤ P) :
    (Subfield.extendScalars hp).toSubfield = P := rfl

set_option maxHeartbeats 500000 in
theorem extend_by_zero (p : ℕ) [Fact p.Prime] [CharP E p]
    {A H : IntermediateField k E} {P Q : Subfield E}
    (hd : A.LinearDisjoint H) (hp : k ≤ P) (hq : k ≤ Q)
    (ha : P ≤ A.toSubfield) (hb : Q ≤ H.toSubfield) (h : DifferentialOn P f) :
    ∃ g : E → E, DifferentialOn (sc P Q) g ∧ (∀ x ∈ P, g x = f x) ∧ Kills Q g := by
  have hh := hd.of_le (A' := Subfield.extendScalars hp) (B' := Subfield.extendScalars hq)
    (fun _ h => ha h) (fun _ h => hb h)
  have he := extend_on_intermediate (U := Subfield.extendScalars hp)
    (V := Subfield.extendScalars hq) (f := f) p hh
  rw [underlying_field hp,underlying_field hq] at he
  exact he h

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

