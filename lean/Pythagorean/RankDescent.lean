import Pythagorean.RankReversal

/-!
# Removing an independent set of parameters in algebraic closure
-/

noncomputable section

namespace Pythagorean.Faces

open Set

variable {E I : Type} [Field E] {F L H : Subfield E} {A Y U : Set E}

theorem relative_inter (ha : A.Finite) (hy : Y.Finite)
    (hr : (geom F).eRk A + (geom F).eRk Y ≤ (geom F).eRk (A ∪ Y))
    (hu : U.Finite) (hh : U ⊆ acl F A) :
    acl F A ∩ acl F (U ∪ Y) ⊆ acl F U := by
  let M := geom F
  have h₁ : U ⊆ acl F A ∩ acl F (U ∪ Y) :=
    subset_inter hh (subset_union_left.trans subset_acl)
  refine reverse_span hu (h₁.trans subset_acl) ?_
  have h₂ : A ∪ Y ⊆ acl F A ∪ acl F (U ∪ Y) :=
    union_subset_union subset_acl (subset_union_right.trans subset_acl)
  have h₃ : M.eRk (acl F A) = M.eRk A := M.eRk_closure_eq _
  have h₄ : M.eRk (acl F (U ∪ Y)) = M.eRk (U ∪ Y) := M.eRk_closure_eq _
  have ht := M.eRk_inter_add_eRk_union_le (acl F A) (acl F (U ∪ Y))
  rw [h₃,h₄] at ht
  have hfin : M.eRk A + M.eRk Y ≠ ⊤ :=
    ENat.add_ne_top.mpr ⟨(M.isRkFinite_of_finite ha).eRk_lt_top.ne,
      (M.isRkFinite_of_finite hy).eRk_lt_top.ne⟩
  apply (ENat.add_le_add_iff_right hfin).mp
  exact (add_le_add le_rfl (hr.trans (M.eRk_mono h₂))).trans
    (ht.trans ((add_le_add le_rfl (M.eRk_union_le_eRk_add_eRk U Y)).trans_eq (by ac_rfl)))

theorem move_independence (ha : A.Finite) (hy : Y.Finite)
    (hr : (geom F).eRk A + (geom F).eRk Y ≤ (geom F).eRk (A ∪ Y))
    (hF : F ≤ L) (hH : (H : Set E) ⊆ acl F Y)
    {x : I → E} (hx : ∀ i, x i ∈ acl F A) (hi : AlgebraicIndependent L x) :
    AlgebraicIndependent H x := by
  refine algebraicIndependent_of_finite_type' (algebraMap H E).injective ?_
  intro t ht _ i hit h
  have he : x i ∈ acl H (x '' t) :=
    mem_acl.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr h)
  have hu : x i ∈ acl F (x '' t ∪ Y) := by
    have hb : H ≤ aclField F (x '' t ∪ Y) :=
      fun _ h' => mem_aclField.mpr (acl_mono subset_union_right (hH h'))
    have hc : x '' t ⊆ aclField F (x '' t ∪ Y) :=
      fun _ h' => mem_aclField.mpr (subset_acl (Or.inl h'))
    exact acl_of_algebraic_entries (mem_acl.mp he) fun _ h' =>
      mem_aclField.mp ((hull_le hb hc) h')
  have hs : x '' t ⊆ acl F A := by
    rintro _ ⟨j,_,rfl⟩
    exact hx j
  have hh := relative_inter ha hy hr (ht.image x) hs ⟨hx i,hu⟩
  apply hi.transcendental_adjoin hit
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  exact algebraic_mono (hull_le (hF.trans (base_le_hull (S := x '' t))) subset_hull)
    (mem_acl.mp hh)

end Pythagorean.Faces

