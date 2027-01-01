import Pythagorean.FrameStabilizer

/-!
# Selecting all labels at vectors fixed by the kernel
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


def selected : Set I := {i | ∀ h ∈ p.stabilizer, b.v (h.val i) = b.v i}

theorem selected_move (g : p.L) {i} (hi : i ∈ p.selected) :
    g.val.val i ∈ p.selected := by
  intro h hh
  have ht := hi _ ((Subgroup.mem_normalizer_iff''.mp (p.normalizes g.property) h).mp hh)
  have he := g.val.property.1.equal_iff.mpr ht
  change b.v ((g.val * (g.val⁻¹ * h * g.val)).val i) = b.v (g.val.val i) at he
  rw [← mul_assoc,mul_inv_cancel_left] at he
  exact he

def perm : p.L →* Equiv.Perm p.selected where
  toFun := fun g =>
    { toFun := fun i => ⟨g.val.val i.val,p.selected_move g i.property⟩
      invFun := fun i => ⟨g.val.val⁻¹ i.val,p.selected_move g⁻¹ i.property⟩
      left_inv := fun i => Subtype.ext (g.val.val.symm_apply_apply i.val)
      right_inv := fun i => Subtype.ext (g.val.val.apply_symm_apply i.val) }
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem perm_val (g : p.L) (i : p.selected) :
    (p.perm g i).val = g.val.val i.val := rfl

theorem orbit_finite [Zero V] (hs : Cross.Sparse b.v) (i : p.selected) :
    {j : p.selected | ∃ g, p.proj g = 1 ∧ p.perm g i = j}.Finite := by
  refine ((finite_multiplicity hs i.val).preimage Subtype.val_injective.injOn).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  rw [← map_one p.proj,p.class_eq] at hg
  exact i.property g.val hg

theorem included {i : I} {δ : ℝ} (hi : b.Gap i δ)
    (small : 2*α ≤ δ) (c : Bool)
    (near : dist (b.v i) (b.U s (b.v (p.key c))) < α) : i ∈ p.selected := by
  intro h hh
  have he := h.property.1.dist_time i (p.key c) s
  simp only [Function.comp_apply,p.fixes_key h hh] at he
  apply Eq.symm
  apply hi
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add near (he.trans_lt near)).trans_le (by rwa [← two_mul]))

end Pins
end Pattern
end Pythagorean.Frames

