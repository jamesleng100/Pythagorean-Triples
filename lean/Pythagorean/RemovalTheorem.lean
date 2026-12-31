import Pythagorean.RemovalProduct

/-!
# Transfer of positive intersection from dominated coordinate marginals

The reference law is the weak limit of uniform finite products. The
comparison law need not be a product or even globally absolutely continuous.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace
open scoped Classical

variable {B J Z I : Type} {X Y : ℕ → Type} [Fintype J]
    [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)] [∀ n, Nonempty (Y n)]
    {b : ∀ n, X n → B} {z : ∀ n, Y n → Z} {P : Ultrafilter ℕ}
    {μ ν : Measure (Ultrafilter (Raw B J Z))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem product_deletion (h : Law P (productPoint b z) μ) :
    Deletion μ (factors (cylinders B Z)) := by
  apply deletion_of_tests (cylinders_algebra B Z) (cylinders_le B Z)
  rintro D S he _ hl _ ⟨U,hu,rfl⟩ E hE
  obtain ⟨V,rfl,hv⟩ := sliced_tests he hl hE
  have hm : joined (factors (cylinders B Z)) (lower D S) ≤ stoneSpace (Raw B J Z) :=
    joined_le fun R _ => cylinders_le B Z R
  rw [tests_generate] at hm ⊢
  refine freeze_identity (tests_algebra _ _) hm (stone_measurable U) ?_
  intro t A ha
  choose A' hA' heq using fun r => lower_cylinder B Z D S (ha r)
  obtain ⟨c,hc⟩ := product_score h hu t hA' V
  rw [funext heq]
  exact ⟨_,hv c,hc⟩

theorem product_transfer [Fintype I] (h : Law P (productPoint b z) μ)
    {K : ℝ} (hk : 0 < K) {T : I → Finset J}
    (hd : ∀ i, ∀ U : Set (Raw B J Z), Uses (T i) U →
      ν.real (stone U) ≤ K * μ.real (stone U))
    {E : I → Set (Raw B J Z)} (he : ∀ i, Uses (T i) (E i))
    (hv : 0 < ν.real (stone (⋂ i, E i))) : 0 < μ.real (stone (⋂ i, E i)) := by
  have hs (i : I) : Dominates μ ν K (factors (cylinders B Z) (T i)) := by
    apply domination (cylinders_algebra _ _ _) (cylinders_le _ _ _) hk.le
    rintro _ ⟨U,hu,rfl⟩
    exact hd i U hu
  rw [stone_iInter] at hv ⊢
  exact positive_intersection (cylinders_factors_mono B J Z) (cylinders_le _ _)
    (product_deletion h) hs hk _ (fun i => measurableSet_generateFrom ⟨_,he i,rfl⟩) hv

end Pythagorean.Removal

