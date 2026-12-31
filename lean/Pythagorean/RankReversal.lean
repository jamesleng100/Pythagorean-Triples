import Pythagorean.FaceMatroid

/-!
# Algebraic reversal for equally long tuples

If r independent outputs are algebraic over r inputs, the inputs
are algebraic over the outputs. Duplications in the input list
are allowed a priori.
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {I J K : Type} [Field K] {B : Subfield K} {X : I → K} {Y : J → K}

def FreeValues (B : Subfield K) (X : I → K) :=
  ∀ i, X i ∉ acl B (X '' {i}ᶜ)

theorem FreeValues.inj (hx : FreeValues B X) : Function.Injective X := by
  intro i j he
  by_contra h
  exact hx i (subset_acl ⟨j,Ne.symm h,he.symm⟩)

theorem FreeValues.indep (hx : FreeValues B X) : (geom B).Indep (range X) := by
  apply (Matroid.indep_iff_forall_notMem_closure_sdiff (subset_univ _)).mpr
  rintro _ ⟨i,rfl⟩ h
  apply hx i
  refine acl_mono ?_ h
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  exact ⟨j,fun he => hj (congrArg X he),rfl⟩

theorem rank_le_of_acl {U V : Set K} (h : U ⊆ acl B V) :
    (geom B).eRk U ≤ (geom B).eRk V :=
  ((geom B).eRk_mono h).trans_eq ((geom B).eRk_closure_eq V)

theorem rank_range_le [Fintype I] (B : Subfield K) (X : I → K) :
    (geom B).eRk (range X) ≤ (Fintype.card I : ℕ∞) := by
  refine ((geom B).eRk_le_encard (range X)).trans ?_
  rw [← (finite_range X).cast_ncard_eq]
  have h : (range X).ncard ≤ Fintype.card I := by
    rw [← Set.image_univ,← Nat.card_eq_fintype_card,← ncard_univ]
    exact ncard_image_le
  exact_mod_cast h

theorem FreeValues.rank [Fintype I] (hx : FreeValues B X) :
    (geom B).eRk (range X) = (Fintype.card I : ℕ∞) := by
  rw [hx.indep.eRk_eq_encard,← (finite_range X).cast_ncard_eq,
    ncard_range_of_injective hx.inj,Nat.card_eq_fintype_card]

theorem FreeValues.card_le [Fintype I] [Fintype J] (hx : FreeValues B X)
    (h : range X ⊆ acl B (range Y)) : Fintype.card I ≤ Fintype.card J := by
  exact_mod_cast hx.rank.symm.le.trans ((rank_le_of_acl h).trans (rank_range_le B Y))

theorem reverse_span {S T : Set K} (hs : S.Finite) (h : S ⊆ acl B T)
    (hr : (geom B).eRk T ≤ (geom B).eRk S) : T ⊆ acl B S := by
  have hu : S ∪ T ⊆ acl B T := union_subset h subset_acl
  have he := ((geom B).isRkFinite_of_finite hs).closure_eq_closure_of_subset_of_eRk_ge_eRk
    subset_union_left ((rank_le_of_acl hu).trans hr)
  unfold acl
  rw [he]
  exact (show T ⊆ S ∪ T from subset_union_right).trans (subset_acl (B := B))

theorem FreeValues.reverse [Fintype I] [Fintype J] (hx : FreeValues B X)
    (h : range X ⊆ acl B (range Y)) (hc : Fintype.card J ≤ Fintype.card I) :
    range Y ⊆ acl B (range X) := by
  apply reverse_span (finite_range X) h
  rw [hx.rank]
  exact (rank_range_le B Y).trans (by exact_mod_cast hc)

theorem FreeValues.enough [Fintype I] [Fintype J]
    (hc : Fintype.card J < Fintype.card I) (h : range X ⊆ acl B (range Y)) :
    ∃ i, X i ∈ acl B (X '' {i}ᶜ) := by
  by_contra! he
  exact (not_le.mpr hc) (FreeValues.card_le he h)

end Pythagorean.Faces

