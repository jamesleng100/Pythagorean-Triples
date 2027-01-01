import Pythagorean.FrameStabilizer

/-!
# The two images determine a countable abelian quotient
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}

namespace Pins

variable (p : Pins b) {g h : b.symmetries} {s t : D} {α β : ℝ}


theorem generate {C : p.L → Prop} (m : ∀ x (hx : x ∈ p.good), C ⟨x,Subgroup.subset_closure hx⟩)
    (o : C 1) (a : ∀ x y, C x → C y → C (x*y)) (i : ∀ x, C x → C x⁻¹) (g : p.L) : C g := by
  exact Subgroup.closure_induction (k := p.good) (p := fun v hv => C ⟨v,hv⟩) m o
    (fun x y hx hy => a ⟨x,hx⟩ ⟨y,hy⟩) (fun x hx => i ⟨x,hx⟩) g.property

theorem project_commute (x y : p.L) : Commute (p.proj x) (p.proj y) := by
  refine p.generate (C := fun z => Commute (p.proj z) (p.proj y)) ?_ ?_ ?_ ?_ x
  · intro g hg
    let u : p.L := ⟨g,Subgroup.subset_closure hg⟩
    refine p.generate (C := fun z => Commute (p.proj u) (p.proj z)) ?_ ?_ ?_ ?_ y
    · intro h hh
      let w : p.L := ⟨h,Subgroup.subset_closure hh⟩
      change p.proj u * p.proj w = p.proj w * p.proj u
      rw [← map_mul,← map_mul,p.class_eq]
      exact commute hg hh
    · rw [map_one]
      exact Commute.one_right _
    · intro a b ha hb
      rw [map_mul]
      exact ha.mul_right hb
    · intro a ha
      rw [map_inv]
      exact ha.inv_right
  · rw [map_one]
    exact Commute.one_left _
  · intro a b ha hb
    rw [map_mul]
    exact ha.mul_left hb
  · intro a ha
    rw [map_inv]
    exact ha.inv_left

theorem onto : Function.Surjective p.proj := QuotientGroup.mk'_surjective p.J

def comm : CommGroup p.Q where
  __ := (inferInstance : Group p.Q)
  mul_comm := by
    intro a b
    obtain ⟨x,rfl⟩ := p.onto a
    obtain ⟨y,rfl⟩ := p.onto b
    exact p.project_commute x y

theorem countable [Countable I] : Countable p.Q := by
  choose u hu using p.onto
  let f : p.Q → Bool → I := fun a c => (u a).val.val (p.key c)
  have hi : Function.Injective f := by
    intro a z he
    rw [← hu a,← hu z,p.class_eq]
    exact fun c => congrArg b.v (congrFun he c)
  exact hi.countable

end Pins
end Pattern
end Pythagorean.Frames

