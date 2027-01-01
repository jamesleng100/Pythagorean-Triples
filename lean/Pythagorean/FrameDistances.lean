import Pythagorean.LabelWordTime

/-!
# Distance tables, time shifts and the permutations preserving the data
-/

noncomputable section

namespace Pythagorean.Frames

open Filter Set MeasureTheory

variable {I V : Type} [MetricSpace V]


structure Pattern (I V : Type) [MetricSpace V] where
  U : D →* (V ≃ᵢ V)
  v : I → V
  rel : AddSubgroup (FreeAbelianGroup I)

namespace Pattern

variable (b : Pattern I V)

def Fits (f : I → V) : Prop :=
  ∀ q t i j, dist (b.U q (f i)) (b.U t (f j)) =
    dist (b.U q (b.v i)) (b.U t (b.v j))

def Preserves (g : Equiv.Perm I) : Prop :=
  ∀ w, FreeAbelianGroup.map g w ∈ b.rel ↔ w ∈ b.rel

variable {b} {f g : I → V}

theorem Fits.compare (h : b.Fits f) (h' : b.Fits g) (q t : D) (i j : I) :
    dist (b.U q (f i)) (b.U t (f j)) = dist (b.U q (g i)) (b.U t (g j)) :=
  (h q t i j).trans (h' q t i j).symm

theorem Fits.dist_eq (h : b.Fits f) (i j : I) : dist (f i) (f j) = dist (b.v i) (b.v j) := by
  simpa using h 1 1 i j

theorem Fits.reindex (h : b.Fits f) {p : Equiv.Perm I} (hp : b.Fits (b.v ∘ p)) :
    b.Fits (f ∘ p) := fun q t i j => (h q t (p i) (p j)).trans (hp q t i j)

theorem Fits.move (h : b.Fits f) (q : D) : b.Fits (fun i => b.U q (f i)) := by
  intro s t i j
  rw [← IsometryEquiv.mul_apply,← IsometryEquiv.mul_apply,← map_mul,← map_mul,
    mul_comm s q,mul_comm t q,map_mul,map_mul,IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,
    IsometryEquiv.dist_eq]
  exact h _ _ _ _

def symmetries (b : Pattern I V) : Subgroup (Equiv.Perm I) where
  carrier := {p | b.Fits (b.v ∘ p) ∧ b.Preserves p}
  one_mem' := by
    refine ⟨fun _ _ _ _ => rfl,fun w => ?_⟩
    change FreeAbelianGroup.map (id : I → I) w ∈ b.rel ↔ _
    rw [FreeAbelianGroup.map_id_apply]
  mul_mem' := by
    rintro p q ⟨hp,hr⟩ ⟨hq,hs⟩
    refine ⟨hp.reindex hq,fun w => ?_⟩
    change FreeAbelianGroup.map (p ∘ q) w ∈ b.rel ↔ _
    rw [FreeAbelianGroup.map_comp,AddMonoidHom.comp_apply,hr,hs]
  inv_mem' := by
    rintro p ⟨hp,hr⟩
    constructor
    · intro q t i j
      simpa [Function.comp] using (hp q t (p⁻¹ i) (p⁻¹ j)).symm
    intro w
    rw [← hr (FreeAbelianGroup.map ⇑(p⁻¹) w),← AddMonoidHom.comp_apply,← FreeAbelianGroup.map_comp,
      show (p ∘ ⇑(p⁻¹)) = id by funext i; simp,FreeAbelianGroup.map_id_apply]

end Pattern
end Pythagorean.Frames

