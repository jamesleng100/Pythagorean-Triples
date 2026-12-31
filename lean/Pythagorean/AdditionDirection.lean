import Pythagorean.ReverseDirection

/-!
# Addition law for the adjusted fields
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

open Set Filter

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] (d : AxisSystem k p C)
    {u w v : Axis}

theorem P_sc_upper (u w : Axis) : sc (d.P u) (d.P w) ≤ (d.AB u w).toSubfield :=
  sc_le (rel_closed _ _) (fun _ h => d.A_AB _ _ (d.P_A _ h))
    (fun _ h => d.A_AB' _ _ (d.P_A _ h))

theorem P_sc_pure (u w : Axis) : Pure p (sc (d.P u) (d.P w)) (d.AB u w) :=
  pure_sc (d.P_pure u) (d.P_pure w) (d.base_P u)

theorem P_mixed (h : Lin3 u w v)
    (hl : d.shifted (u+w+v) ≤ sc (d.P u) (d.A (w+v)).toSubfield)
    (hr : d.shifted (u+w+v) ≤ sc (d.P w) (d.A (u+v)).toSubfield) :
    d.shifted (u+w+v) ≤ sc (sc (d.P u) (d.P w)) (d.A v).toSubfield := by
  let Q := sc (d.P w) (d.A v).toSubfield
  have hq : Q ≤ (d.AB w v).toSubfield :=
    sc_le (rel_closed _ _) (fun _ h => d.A_AB _ _ (d.P_A _ h)) fun _ h => d.A_AB' _ _ h
  have hp : Pure p Q (d.AB w v) :=
    pure_sc (d.P_pure w) (pure_inside (L := (d.A v).toSubfield) Subset.rfl) (d.base_P w)
  have h₁ : d.shifted (u+w+v) ≤ sc (d.P u) (d.AB w v).toSubfield :=
    hl.trans (sc_mono le_rfl (fun _ h => d.algebraic_add w v h))
  have h₂ : d.shifted (u+w+v) ≤ sc (d.A u).toSubfield Q := by
    refine hr.trans (sc_le (sc_closed _ _) (sc_left.trans sc_right) ?_)
    have hs : (d.AB u v).toSubfield ≤ sc (d.A u).toSubfield Q := by
      have he : (d.AB u v).toSubfield ≤ sc (d.A u).toSubfield (d.A v).toSubfield := by
        let : IsAlgClosed (d.A u).toSubfield := closureOver_ac _ _
        let : IsAlgClosed (d.A v).toSubfield := closureOver_ac _ _
        unfold sc
        rw [sep_perfect_hull p]
        exact constants_mono (hull_le ((base_closure k (d.Z u)).trans base_le_hull)
          (union_subset (fun _ h => base_le_hull (closure_subset h))
            fun _ h => subset_hull (closure_subset h)))
      exact he.trans (sc_mono le_rfl sc_right)
    exact fun _ h => hs (d.algebraic_add u v h)
  rw [sc_assoc]
  have hd := (d.triple h.swap.swap_last).symm
  exact fun _ hx => mixed_sep hd (fun a => d.base_P u a.property) (d.P_A u) hq
    (d.P_pure u) hp (h₁ hx) (h₂ hx)

theorem P_add (h : Lin2 u w) : d.P (u+w) ≤ sc (d.P u) (d.P w) := by
  have hd := h.generic_triple
  apply d.minimal_direction (d.algebraic_add u w) (hd.mono fun _ hv => d.triple hv)
    ((d.base_P u).trans sc_left) (d.P_sc_upper u w) (sc_closed _ _) (d.P_sc_pure u w)
  filter_upwards [hd,(directions_shift w).eventually (d.generic_add u),
    (directions_shift u).eventually (d.generic_add w)] with v hv h₁ h₂
  apply d.P_mixed hv
  · rw [add_assoc]
    exact h₁
  rw [add_comm u w,add_assoc]
  exact h₂

end Pythagorean.Faces.AxisSystem

