import Pythagorean.FramePins

/-!
# The subgroup fixing the vectors of the two test labels is normal
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


def stabilizer : Subgroup b.symmetries where
  carrier := {g | p.agree g 1}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro g h hg hh c
    exact (g.property.1.equal_iff.mpr (hh c)).trans (hg c)
  inv_mem' := by
    intro g hg c
    apply g.property.1.equal_iff.mp
    change b.v (g.val (g.val⁻¹ (p.key c))) = b.v (g.val (p.key c))
    rw [show g.val (g.val⁻¹ (p.key c)) = p.key c from g.val.apply_symm_apply _]
    exact (hg c).symm

def L := Subgroup.closure p.good

theorem fixes_key (h : b.symmetries) (hh : h ∈ p.stabilizer) (c : Bool) :
    b.v (h.val (p.key c)) = b.v (p.key c) := hh c

theorem normalizes_good (hg : g ∈ p.good) (hh : h ∈ p.stabilizer) :
    g⁻¹ * h * g ∈ p.stabilizer := by
  obtain ⟨s,hs⟩ := hg
  have ht : p.Close (h*g) s (6*p.ε) := by
    intro c
    have he := h.property.1.dist_time (g.val (p.key c)) (p.key c) s
    simp only [Function.comp_apply,p.fixes_key h hh] at he
    exact he.trans_lt (hs c)
  have he := ht.agree hs (by linarith [p.pos])
  intro c
  have hv := (g⁻¹).property.1.equal_iff.mpr (he c)
  change b.v ((g⁻¹ * (h*g)).val (p.key c)) = b.v ((g⁻¹*g).val (p.key c)) at hv
  rw [← mul_assoc,inv_mul_cancel] at hv
  exact hv

theorem normalizes : p.L ≤ Subgroup.normalizer p.stabilizer := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  refine Subgroup.mem_normalizer_iff''.mpr fun h => ⟨p.normalizes_good hg,?_⟩
  intro ht
  have he := p.normalizes_good (good_inv hg) ht
  rw [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_assoc,mul_inv_cancel,mul_one] at he
  exact he

def J := p.stabilizer.comap p.L.subtype

instance normal : p.J.Normal := by
  constructor
  intro h hh g
  exact (Subgroup.mem_normalizer_iff.mp (p.normalizes g.property) h.val).mp hh

abbrev Q := p.L ⧸ p.J

abbrev proj := QuotientGroup.mk' p.J

theorem class_eq {g h : p.L} : p.proj g = p.proj h ↔ p.agree g.val h.val := by
  change (g : p.L ⧸ p.J) = (h : p.L ⧸ p.J) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro ht c
    have hv := g.val.property.1.equal_iff.mpr (p.fixes_key (g.val⁻¹ * h.val) ht c)
    change b.v ((g.val * (g.val⁻¹ * h.val)).val (p.key c)) = b.v (g.val.val (p.key c)) at hv
    rw [mul_inv_cancel_left] at hv
    exact hv.symm
  intro he c
  have hv := (g.val⁻¹).property.1.equal_iff.mpr (he c)
  change b.v ((g.val⁻¹*g.val).val (p.key c)) = b.v ((g.val⁻¹*h.val).val (p.key c)) at hv
  rw [inv_mul_cancel] at hv
  exact hv.symm

end Pins
end Pattern
end Pythagorean.Frames

