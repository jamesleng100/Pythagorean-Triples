import Pythagorean.FrameDistances
import Pythagorean.LabelDiscrete

/-!
# Separation at a label and all its translates under symmetries
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


namespace Pattern

variable {b : Pattern I V}


def Gap (b : Pattern I V) (i : I) (δ : ℝ) : Prop :=
  ∀ j, dist (b.v i) (b.v j) < δ → b.v i = b.v j

theorem gaps [Zero V] (h : Cross.Sparse b.v) (i : I) : ∃ δ > 0, b.Gap i δ := by
  obtain ⟨ε,hε,hs⟩ := h.2 (b.v i) (h.1 i)
  let F := b.v '' {j | dist (b.v j) (b.v i) < ε} \ {b.v i}
  have hc : IsClosed F := (show F.Finite from (hs.image b.v).diff).isClosed
  have hm : b.v i ∈ Fᶜ := fun h => h.2 rfl
  obtain ⟨η,hη,hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hm
  refine ⟨min ε η,lt_min hε hη,?_⟩
  intro j hj
  rw [dist_comm] at hj
  by_contra he
  exact hb (lt_min_iff.mp hj).2 ⟨⟨j,(lt_min_iff.mp hj).1,rfl⟩,Ne.symm he⟩

theorem finite_multiplicity [Zero V] (h : Cross.Sparse b.v) (i : I) :
    {j | b.v j = b.v i}.Finite := by
  obtain ⟨ε,hε,hs⟩ := h.2 (b.v i) (h.1 i)
  refine hs.subset ?_
  intro j hj
  exact show dist (b.v j) (b.v i) < ε by rw [show b.v j = b.v i from hj,dist_self]; exact hε

theorem Fits.dist_time {f : I → V} (hf : b.Fits f) (i j : I) (q : D) :
    dist (f i) (b.U q (f j)) = dist (b.v i) (b.U q (b.v j)) := by
  simpa using hf 1 q i j

theorem Fits.equal_iff {f : I → V} (hf : b.Fits f) {i j : I} :
    f i = f j ↔ b.v i = b.v j := by
  rw [← dist_eq_zero,hf.dist_eq,dist_eq_zero]

theorem Fits.gap_iff {f : I → V} (hf : b.Fits f) {i : I} {δ : ℝ} :
    (∀ j, dist (f i) (f j) < δ → f i = f j) ↔ b.Gap i δ := by
  simp only [Gap,hf.dist_eq,hf.equal_iff]

theorem Gap.move {i : I} {δ : ℝ} (h : b.Gap i δ) (g : b.symmetries) : b.Gap (g.val i) δ := by
  intro j
  obtain ⟨l,rfl⟩ := g.val.surjective j
  exact (g.property.1.gap_iff.mpr h) l

theorem mul_time (b : Pattern I V) (s t : D) (v : V) :
    b.U (s*t) v = b.U s (b.U t v) := by rw [map_mul,IsometryEquiv.mul_apply]

theorem inverse_time (b : Pattern I V) (s : D) (v : V) :
    b.U s⁻¹ (b.U s v) = v := by simp only [map_inv,IsometryEquiv.inv_apply_self]

theorem shift_distance (b : Pattern I V) (s : D) (x y : V) :
    dist (b.U s x) y = dist x (b.U s⁻¹ y) := by
  rw [← (b.U s⁻¹).dist_eq (b.U s x) y,b.inverse_time]

end Pattern
end Pythagorean.Frames

