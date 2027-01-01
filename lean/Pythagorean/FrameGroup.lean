import Pythagorean.FrameSelected
import Pythagorean.ArithRelation

/-!
# The countable group of selected phase labels and its permutation action
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


open Labels

abbrev W := FreeAbelianGroup p.selected

abbrev embed := FreeAbelianGroup.map (Subtype.val : p.selected → I)

def relations : AddSubgroup p.W := b.rel.comap p.embed

abbrev Z := p.W ⧸ p.relations

abbrev factor := QuotientAddGroup.mk' p.relations

theorem surjective : Function.Surjective p.factor := QuotientAddGroup.mk'_surjective _

theorem lift_countable [Countable I] : Countable p.Z := by
  haveI : Countable p.W := Relations.countable_words _
  exact p.surjective.countable

theorem factor_zero (w : p.W) : p.factor w = 0 ↔ p.embed w ∈ b.rel :=
  QuotientAddGroup.eq_zero_iff w

theorem factor_iff (u v : p.W) : p.factor u = p.factor v ↔ p.embed (u-v) ∈ b.rel := by
  rw [← p.factor_zero,map_sub,sub_eq_zero]

def rep (z : p.Z) : p.W := (p.surjective z).choose

theorem rep_eq (z : p.Z) : p.factor (p.rep z) = z := (p.surjective z).choose_spec

abbrev generator (i : p.selected) := p.factor (FreeAbelianGroup.of i)

abbrev reindex (g : p.L) := FreeAbelianGroup.map (p.perm g)

theorem map_rel (g : p.L) : p.relations ≤ p.relations.comap (p.reindex g) := by
  intro w hw
  change p.embed (p.reindex g w) ∈ b.rel
  have he : p.embed (p.reindex g w) = FreeAbelianGroup.map g.val.val (p.embed w) := by
    unfold embed reindex
    rw [← AddMonoidHom.comp_apply,← FreeAbelianGroup.map_comp,← AddMonoidHom.comp_apply,
      ← FreeAbelianGroup.map_comp]
    rfl
  rw [he,g.val.property.2]
  exact hw

def act (g : p.L) : p.Z →+ p.Z :=
  QuotientAddGroup.map p.relations p.relations (p.reindex g) (p.map_rel g)

theorem act_apply (g : p.L) (w : p.W) : p.act g (p.factor w) = p.factor (p.reindex g w) := rfl

theorem act_one (z : p.Z) : p.act 1 z = z := by
  obtain ⟨w,rfl⟩ := p.surjective z
  rw [p.act_apply]
  change p.factor (FreeAbelianGroup.map id w) = _
  rw [FreeAbelianGroup.map_id_apply]

theorem act_mul (g h : p.L) (z : p.Z) : p.act (g*h) z = p.act g (p.act h z) := by
  obtain ⟨w,rfl⟩ := p.surjective z
  rw [p.act_apply,p.act_apply,p.act_apply]
  change p.factor (FreeAbelianGroup.map (p.perm g ∘ p.perm h) w) = _
  rw [FreeAbelianGroup.map_comp]
  rfl

def R : p.L →* AddAut p.Z where
  toFun g := {
    toFun := p.act g
    invFun := p.act g⁻¹
    map_add' := map_add _
    left_inv := fun z => by rw [← p.act_mul,inv_mul_cancel,p.act_one]
    right_inv := fun z => by rw [← p.act_mul,mul_inv_cancel,p.act_one] }
  map_one' := AddEquiv.ext p.act_one
  map_mul' g h := AddEquiv.ext (p.act_mul g h)

theorem R_apply (g : p.L) (w : p.W) : p.R g (p.factor w) = p.factor (p.reindex g w) := rfl

end Pins
end Pattern
end Pythagorean.Frames

