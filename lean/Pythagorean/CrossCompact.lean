import Mathlib

/-!
# A compactness test using finite orthogonal families

Near a supremum of finite sums of squared image norms, the map
is small on the orthogonal complement of the chosen finite span.
This proof does not choose a basis.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

def SmallFamily (s : Finset B) : Prop :=
  (∀ w ∈ s, ‖w‖ ≤ 1) ∧ ∀ w ∈ s, ∀ v ∈ s, w ≠ v → ⟪w,v⟫_ℂ = 0

theorem SmallFamily.enlarge [DecidableEq B] {s : Finset B} (h : SmallFamily s) {v : B}
    (hv : v ∈ (Submodule.span ℂ (s : Set B))ᗮ) (hn : ‖v‖ ≤ 1) :
    SmallFamily (insert v s) := by
  have ho (w : B) (hw : w ∈ s) : ⟪w,v⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hv w (Submodule.subset_span hw)
  constructor
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact hn
    exact h.1 _ h'
  intro w hw u hu hne
  rcases Finset.mem_insert.mp hw with rfl | h₁ <;>
    rcases Finset.mem_insert.mp hu with rfl | h₂
  · exact (hne rfl).elim
  · exact inner_eq_zero_symm.mp (ho _ h₂)
  · exact ho _ h₁
  exact h.2 _ h₁ _ h₂ hne

theorem compact_of_energy (T : B →L[ℂ] A) (C : ℝ)
    (h : ∀ s : Finset B, SmallFamily s → ∑ v ∈ s, ‖T v‖ ^ 2 ≤ C) :
    IsCompactOperator T := by
  classical
  let E := {a : ℝ | ∃ s : Finset B, SmallFamily s ∧ a = ∑ v ∈ s, ‖T v‖ ^ 2}
  have hb : BddAbove E := ⟨C,by rintro _ ⟨s,hs,rfl⟩; exact h s hs⟩
  have hn : E.Nonempty := ⟨0,∅,by simp [SmallFamily],by simp⟩
  let D := {L : B →L[ℂ] A | IsCompactOperator L}
  have hd : IsClosed D := isClosed_setOfPred_isCompactOperator
  change T ∈ D
  rw [← hd.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let δ := ε/2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨_,⟨s,hs,rfl⟩,hmax⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup E) (sq_pos_of_pos hδ))
  let W := Submodule.span ℂ (s : Set B)
  letI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  have hsmall (v : B) (hv : v ∈ Wᗮ) (hn' : ‖v‖ ≤ 1) : ‖T v‖ ≤ δ := by
    by_cases hv' : v ∈ s
    · have hz : v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp
        ((W.mem_orthogonal _).mp hv _ (Submodule.subset_span hv'))
      rw [hz,map_zero,norm_zero]
      exact hδ.le
    have he : ∑ w ∈ insert v s, ‖T w‖ ^ 2 ≤ sSup E :=
      le_csSup hb ⟨_,hs.enlarge hv hn',rfl⟩
    rw [Finset.sum_insert hv'] at he
    nlinarith
  let L := T ∘L W.starProjection
  have hl : IsCompactOperator L :=
    (isCompactOperator_of_locallyCompactSpace_dom W.orthogonalProjectionOnto).clm_comp
      (T ∘L W.subtypeL)
  refine ⟨L,hl,?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (opNorm_le_of_unit_norm hδ.le ?_) (half_lt_self hε)
  intro v hv
  change ‖T v - T (W.starProjection v)‖ ≤ δ
  rw [← map_sub]
  apply hsmall _ (W.sub_starProjection_mem_orthogonal v)
  rw [← W.starProjection_orthogonal_val]
  exact ((Wᗮ).norm_starProjection_apply_le v).trans_eq hv

end Pythagorean.Cross

