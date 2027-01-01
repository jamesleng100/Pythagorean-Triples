import Mathlib

/-!
# Measurably reconstruct vectors from countably many scalar products
-/

noncomputable section

namespace Pythagorean.Cross

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


open MeasureTheory TopologicalSpace Set

variable [SecondCountableTopology H]

theorem eq_of_dense_inner {u v : H}
    (h : ∀ n, ⟪u,denseSeq H n⟫_ℂ = ⟪v,denseSeq H n⟫_ℂ) : u = v := by
  apply ext_inner_right ℂ
  intro x
  have hc : IsClosed {x | ⟪u,x⟫_ℂ = ⟪v,x⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  exact closure_minimal (range_subset_iff.mpr h) hc (denseRange_denseSeq H x)

theorem read_vectors (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SecondCountableTopology H] :
    ∃ F : (ℕ → ℂ) → H, StronglyMeasurable F ∧
      ∀ v : H, F (fun n => ⟪v,denseSeq H n⟫_ℂ) = v := by
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let g (v : H) := fun n => ⟪v,denseSeq H n⟫_ℂ
  have hg : Measurable g := measurable_pi_lambda _ fun n =>
    (continuous_id.inner continuous_const).measurable
  have hi : Function.Injective g := fun _ _ h => eq_of_dense_inner (congrFun h)
  obtain ⟨F,hF,he⟩ := (hg.measurableEmbedding hi).exists_measurable_extend
    (measurable_id (α := H)) (fun _ => inferInstance)
  exact ⟨F,hF.stronglyMeasurable,congrFun he⟩

end Pythagorean.Cross

