import Pythagorean.FrameGroup

/-!
# Finite kernel orbits and measurable images of every integer word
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

theorem finite_words [Zero V] (hs : Cross.Sparse b.v) (w : p.W) :
    ∃ B : Set p.W, B.Finite ∧ ∀ g : p.L, p.proj g = 1 → p.reindex g w ∈ B := by
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨{0},finite_singleton _,fun g _ => map_zero (p.reindex g)⟩
  | of i =>
    refine ⟨_,(p.orbit_finite hs i).image FreeAbelianGroup.of,?_⟩
    intro g hg
    exact ⟨p.perm g i,⟨g,hg,rfl⟩,(FreeAbelianGroup.map_of_apply _ _).symm⟩
  | neg _ ih =>
    obtain ⟨S,hS,h⟩ := ih
    refine ⟨_,hS.image Neg.neg,fun g hg => ⟨_,h g hg,?_⟩⟩
    exact (map_neg _ _).symm
  | add _ _ ix iy =>
    obtain ⟨S,hS,hx⟩ := ix
    obtain ⟨T,hT,hy⟩ := iy
    refine ⟨_,(hS.prod hT).image (fun z => z.1 + z.2),fun g hg => ?_⟩
    exact ⟨(_,_),⟨hx g hg,hy g hg⟩,(map_add _ _ _).symm⟩

theorem small_kernel [Zero V] (hs : Cross.Sparse b.v) : SmallKernel p.proj p.R := by
  classical
  intro z
  obtain ⟨w,rfl⟩ := p.surjective z
  obtain ⟨B,hB,h⟩ := p.finite_words hs w
  refine ⟨(hB.image p.factor).toFinset,fun g hg => ?_⟩
  exact (hB.image p.factor).mem_toFinset.mpr ⟨_,h g hg,rfl⟩

variable {X : Type} [MeasurableSpace X] [Countable I] [MeasurableSpace p.Z]
  [MeasurableSingletonClass p.Z]

theorem action_meas {u : X → p.L}
    (hu : ∀ i j, MeasurableSet {x | (u x).val.val i = j}) (z : p.Z) :
    Measurable (fun x => p.R (u x) z) := by
  letI : Countable p.Z := p.lift_countable
  obtain ⟨w,rfl⟩ := p.surjective z
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp only [map_zero]; exact measurable_const
  | of i =>
    letI : MeasurableSpace p.selected := ⊤
    letI : MeasurableSingletonClass p.selected := ⟨fun _ => trivial⟩
    have hm : Measurable (fun x => p.perm (u x) i) := by
      apply measurable_to_countable'
      intro j
      have he : (fun x => p.perm (u x) i) ⁻¹' {j} = {x | (u x).val.val i.val = j.val} := by
        ext x
        exact Subtype.ext_iff
      rw [he]
      exact hu _ _
    simp only [p.R_apply,reindex,FreeAbelianGroup.map_of_apply]
    exact (measurable_of_countable p.generator).comp hm
  | neg w ih =>
    simp only [map_neg]
    exact ih.neg
  | add w z iw iz =>
    simp only [map_add]
    exact iw.add iz

end Pins
end Pattern
end Pythagorean.Frames

