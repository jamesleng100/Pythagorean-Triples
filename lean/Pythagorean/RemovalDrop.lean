import Pythagorean.RemovalChoice

/-!
# Eliminating the factor shared by the active events

Conditionally on the retained events, less than one k-th of a cell
is lost to any one of the k original constraints.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace Finset

variable {Ω I : Type} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] [Fintype I] [Nonempty I]
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B C : Set Ω} {E : I → Set Ω}
    {W : I → MeasurableSpace Ω}
    {S : Set (Set Ω)} {K : ℝ}

def Projects (μ : Measure Ω) (U W A : MeasurableSpace Ω) :=
  ∀ (T V : Set Ω), MeasurableSet[U] T → MeasurableSet[A] V →
    (∫ x in V, chance (m := m) μ W T x ∂μ) = μ.real (T ∩ V)

theorem recover_intersection (μ : Measure Ω) [IsFiniteMeasure μ] (B C : Set Ω)
    (E : I → Set Ω) {V : Set Ω} (hv : V ⊆ B)
    (h : ∀ i, (Fintype.card I : ℝ) * μ.real ((C \ E i) ∩ V) < μ.real (C ∩ V)) :
    0 < μ.real (B ∩ ⋂ i, E i) := by
  have ht := sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at ht
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := lt_of_mul_lt_mul_left ht hi.le
  have hs : C ∩ V ⊆ (B ∩ ⋂ i, E i) ∪ ⋃ i, (C \ E i) ∩ V := by
    rintro x ⟨hx,hx'⟩
    by_cases he : ∀ i, x ∈ E i
    · exact Or.inl ⟨hv hx',mem_iInter.mpr he⟩
    obtain ⟨i,hi⟩ := not_forall.mp he
    exact Or.inr (mem_iUnion.mpr ⟨i,⟨hx,hi⟩,hx'⟩)
  have hu := (measureReal_mono (μ := μ) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
  linarith

theorem drop_shared (hs : IsSetAlgebra S) (hS : generateFrom S ≤ m)
    (hA : A ≤ m) (hw : ∀ i, W i ≤ A)
    (hd : ∀ i, Dominates μ ν K (W i ⊔ generateFrom S)) (hk : 0 < K)
    (hp : ∀ i, Projects μ (W i ⊔ generateFrom S) (W i) A)
    (hb : MeasurableSet[A] B) (he : ∀ i, MeasurableSet[W i ⊔ generateFrom S] (E i))
    (hv : 0 < ν.real (B ∩ ⋂ i, E i)) :
    ∃ F : I → Set Ω, (∀ i, MeasurableSet[W i] (F i)) ∧
      0 < ν.real (B ∩ ⋂ i, F i) ∧
      (0 < μ.real (B ∩ ⋂ i, F i) → 0 < μ.real (B ∩ ⋂ i, E i)) := by
  let k := (Fintype.card I : ℝ)
  obtain ⟨C,hc,hg⟩ := common_good_cell hs
    (fun i => sup_le ((hw i).trans hA) hS) hS hd hk (hA _ hb) he
    (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) hv
  let F := fun i => good μ (W i) k C (E i)
  have hf (i) : MeasurableSet[W i] (F i) := good_measurable _ _ _ _ _
  refine ⟨F,hf,hg,?_⟩
  intro h
  let V := B ∩ ⋂ i, F i
  have hm : MeasurableSet[A] V := hb.inter (MeasurableSet.iInter fun i => hw i _ (hf i))
  apply recover_intersection μ B C E (V := V) inter_subset_left
  intro i
  have hC : MeasurableSet[W i ⊔ generateFrom S] C :=
    (show generateFrom S ≤ W i ⊔ generateFrom S from le_sup_right) _
      (measurableSet_generateFrom hc)
  exact good_strict (hA _ hm) h (show V ⊆ F i from fun _ hx => mem_iInter.mp hx.2 i)
    (hp i _ _ hC hm) (hp i _ _ (hC.diff (he i)) hm)

end Pythagorean.Removal

