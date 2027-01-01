import Mathlib

/-!
# The essential range span of a family of operators

A vector is orthogonal to the active space precisely when almost
every reverse operator kills it. No measurable structure on the
space of operators is needed.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
  {A B E : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def silent (μ : Measure X) (F : X → B →L[ℂ] A) : Submodule ℂ A where
  carrier := {v | ∀ᵐ x ∂μ, ((F x)†) v = 0}
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    exact Eventually.of_forall fun _ => map_zero _
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_setOf_eq] at hu hv ⊢
    filter_upwards [hu,hv] with x hx hy
    rw [map_add,hx,hy,zero_add]
  smul_mem' := by
    intro r v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    filter_upwards [hv] with x hx
    rw [map_smul,hx,smul_zero]

abbrev active (μ : Measure X) (F : X → B →L[ℂ] A) := (silent μ F)ᗮ

variable [SecondCountableTopology A] {F : X → B →L[ℂ] A}

theorem simultaneous {V : Submodule ℂ A} {p : X → A → Prop}
    (hc : ∀ x, IsClosed {v | p x v}) (h : ∀ v ∈ V, ∀ᵐ x ∂μ, p x v) :
    ∀ᵐ x ∂μ, ∀ v ∈ V, p x v := by
  filter_upwards [ae_all_iff.mpr fun i => h _ (denseSeq V i).property] with x hx v hv
  have he : Set.range (denseSeq V) ⊆ {w : V | p x w} := by
    rintro _ ⟨i,rfl⟩
    exact hx i
  exact closure_minimal he ((hc x).preimage continuous_subtype_val) (denseRange_denseSeq V ⟨v,hv⟩)

theorem silent_all (μ : Measure X) (F : X → B →L[ℂ] A) :
    ∀ᵐ x ∂μ, ∀ v ∈ silent μ F, ((F x)†) v = 0 :=
  simultaneous (fun x => isClosed_eq (((F x)†)).continuous continuous_const) (fun _ h => h)

theorem range_active (μ : Measure X) (F : X → B →L[ℂ] A) :
    ∀ᵐ x ∂μ, ∀ v, F x v ∈ active μ F := by
  filter_upwards [silent_all μ F] with x hx v
  refine ((silent μ F).mem_orthogonal _).mpr fun w hw => ?_
  rw [← adjoint_inner_left,hx w hw,inner_zero_left]

theorem active_orthogonal (μ : Measure X) (F : X → B →L[ℂ] A) :
    (active μ F)ᗮ = silent μ F := by
  refine le_antisymm ?_ (Submodule.le_orthogonal_orthogonal _)
  intro v hv
  change ∀ᵐ x ∂μ, ((F x)†) v = 0
  filter_upwards [range_active μ F] with x hx
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [adjoint_inner_right]
  exact ((active μ F).mem_orthogonal _).mp hv _ (hx _)

theorem agree_active {L M : A →L[ℂ] E}
    (h : ∀ᵐ x ∂μ, ∀ v, L (F x v) = M (F x v)) :
    ∀ u ∈ active μ F, L u = M u := by
  intro u hu
  have hh (w : E) : ((L-M)†) w ∈ silent μ F := by
    change ∀ᵐ x ∂μ, ((F x)†) (((L-M)†) w) = 0
    filter_upwards [h] with x hx
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [adjoint_inner_right,adjoint_inner_right,sub_apply,hx,sub_self,inner_zero_left]
  apply sub_eq_zero.mp
  rw [← sub_apply]
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [← adjoint_inner_left]
  exact ((silent μ F).mem_orthogonal _).mp hu _ (hh _)

theorem map_active {L : A →L[ℂ] E} {W : Submodule ℂ E} [W.HasOrthogonalProjection]
    (h : ∀ᵐ x ∂μ, ∀ v, L (F x v) ∈ W) :
    ∀ u ∈ active μ F, L u ∈ W := by
  intro u hu
  rw [← W.orthogonal_orthogonal]
  refine ((Wᗮ).mem_orthogonal _).mpr fun w hw => ?_
  rw [← adjoint_inner_left]
  apply ((silent μ F).mem_orthogonal _).mp hu
  change ∀ᵐ x ∂μ, ((F x)†) ((L†) w) = 0
  filter_upwards [h] with x hx
  refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
  rw [adjoint_inner_right,adjoint_inner_right]
  exact (W.mem_orthogonal _).mp hw _ (hx _)

end Pythagorean.Cross

