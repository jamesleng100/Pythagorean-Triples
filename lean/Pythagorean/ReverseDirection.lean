import Pythagorean.ChooseDirection

/-!
# Recovering the lower field by subtraction

If a larger field of parameters passes the generic tests, subtracting
one generic direction and projecting away its independent field shows
that this candidate contains the prescribed lower bound automatically.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter

variable {E : Type} [Field E] {k A B Q : Subfield E}
    {p C : ℕ} [Fact p.Prime] [CharP E p]

theorem powered_sc_le (ha : powered p C A ≤ Q) (hb : powered p C B ≤ Q) (hq : sep Q = Q) :
    powered p C (sc A B) ≤ Q := by
  have hs : hull A (B : Set E) ≤ Q.comap (iterateFrobenius E p C) :=
    hull_le (Subfield.map_le_iff_le_comap.mp ha)
      fun _ h => (Subfield.map_le_iff_le_comap.mp hb) h
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Subfield.mem_map.mp hx
  exact hq.le (map_sep (L := Q) (iterateFrobenius E p C) (fun _ h => hs h) hy)

namespace AxisSystem

variable (d : AxisSystem k p C) {u v : Axis} {D : IntermediateField k E}

theorem recover_lower (hd : D.LinearDisjoint (d.A v)) (ha : d.A u ≤ D)
    (hk : k ≤ Q) (hq : Q ≤ D.toSubfield) (hc : sep Q = Q)
    (h : d.shifted (u+v) ≤ sc Q (d.A v).toSubfield) : d.lower u ≤ Q := by
  have hb : d.shifted u ≤ sc (d.B (u+v)) (d.B v) := by
    simpa only [add_neg_cancel_right,d.B_neg] using d.sum_delay (u+v) (-v)
  have ht : powered p C (d.B v) ≤ sc Q (d.A v).toSubfield :=
    (powered_le _).trans ((d.B_A v).trans sc_right)
  have hm : d.lower u ≤ sc Q (d.A v).toSubfield := by
    rw [lower,powered_add]
    exact (powered_mono hb).trans (powered_sc_le h ht (sc_closed _ _))
  intro x hx
  have he : x ∈ D := ha (d.B_A _ (powered_le _ hx))
  exact hc.le (sep_descent hd (fun a => hk a.property) hq he (hm hx))

variable [IsAlgClosed E] [IsAlgClosed k]

theorem minimal_direction (ha : d.A u ≤ D) (hd : ∀ᶠ v in directions, D.LinearDisjoint (d.A v))
    (hk : k ≤ Q) (hq : Q ≤ D.toSubfield) (hc : sep Q = Q) (hu : Pure p Q D)
    (h : ∀ᶠ v in directions, d.shifted (u+v) ≤ sc Q (d.A v).toSubfield) : d.P u ≤ Q := by
  obtain ⟨v,hv,he⟩ := (hd.and h).exists
  exact (d.least u).least D Q ha hd (d.recover_lower hv ha hk hq hc he) hq hu hc
    (h.mono fun _ hs _ hx => hs hx)

end AxisSystem

end Pythagorean.Faces

