import Pythagorean.Rare

/-!
# Removing negligible events within the support of the weights
-/

noncomputable section

namespace Pythagorean

open Set Filter
open scoped Topology

variable {ι κ : Type} {u : ι → Weights} {E A : Set Param} {F : Filter ι}

theorem Rare.of_support (ha : Rare u F A)
    (h : ∀ᶠ i in F, ∀ p ∈ (u i).shapes, p ∈ E → p ∈ A) : Rare u F E := by
  unfold Rare at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha ?_ ?_
  · filter_upwards with i
    exact (u i).mean_nonneg fun p => by by_cases he : p ∈ E <;> simp [he]
  filter_upwards [h] with i hi
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases he : p ∈ E
  · simp [he,hi _ hp he]
  by_cases he' : p ∈ A <;> simp [he,he']

theorem Rare.curry_limits {v : ι × κ → Weights} {L : Filter κ}
    (h : ∀ᶠ j in F, Rare (fun i => v (j,i)) L E) : Rare v (F.curry L) E :=
  Tendsto.curry (f := fun j i => (v (j,i)).mean (E.indicator fun _ => (1:ℝ))) h

theorem Rare.refine {L : Filter ι} (h : Rare u F E) (hv : L ≤ F) : Rare u L E :=
  Tendsto.mono_left h hv

end Pythagorean

