import Mathlib

/-!
# Approximating an event after adding one family of sets

On the cells specified by finitely many tests from the new family
the approximating event is measurable for the old factor.
-/

noncomputable section

namespace Pythagorean.Removal

open MeasureTheory MeasurableSpace Set
open scoped symmDiff ENNReal Classical

variable {Ω : Type} {W : MeasurableSpace Ω} {S : Set (Set Ω)}

theorem approximate [m : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hS : IsSetAlgebra S) (hm : generateFrom S ≤ m)
    {A : Set Ω} (ha : MeasurableSet[generateFrom S] A) {ε : ℝ} (he : 0 < ε) :
    ∃ B ∈ S, μ.real (B ∆ A) < ε := by
  have hc : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ S ∧ μ.trim hm (⋃₀ D)ᶜ = 0 := by
    refine ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hS.univ_mem,?_⟩
    simp
  obtain ⟨B,hb,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα := generateFrom S) (μ := μ.trim hm)
    hS.isSetRing hc rfl ha (ENNReal.ofReal_pos.mpr he)
  have hb' : MeasurableSet[generateFrom S] B := measurableSet_generateFrom hb
  rw [trim_measurableSet_eq hm (hb'.symmDiff ha)] at h
  exact ⟨B,hb,(ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr h
    |>.trans_eq (ENNReal.toReal_ofReal he.le)⟩

def decides (C : Set Ω) (t : Finset (Set Ω)) :=
  ∀ U ∈ t, C ⊆ U ∨ C ⊆ Uᶜ

def splitSets (W : MeasurableSpace Ω) (S : Set (Set Ω)) :=
  {A : Set Ω | MeasurableSet[W ⊔ generateFrom S] A ∧
    ∃ t : Finset (Set Ω), (∀ U ∈ t, U ∈ S) ∧ ∀ C, decides C t →
      ∃ B : Set Ω, MeasurableSet[W] B ∧ C ∩ A = C ∩ B}

theorem split_old {A : Set Ω} (ha : MeasurableSet[W] A) : A ∈ splitSets W S :=
  ⟨(show W ≤ W ⊔ generateFrom S from le_sup_left) _ ha,∅,by simp,fun _ _ => ⟨A,ha,rfl⟩⟩

theorem split_new {A : Set Ω} (ha : A ∈ S) : A ∈ splitSets W S := by
  refine ⟨(show generateFrom S ≤ W ⊔ generateFrom S from le_sup_right) _
    (measurableSet_generateFrom ha),{A},by simpa using ha,?_⟩
  intro C hc
  rcases hc A (Finset.mem_singleton_self _) with h|h
  · exact ⟨univ,MeasurableSet.univ,by rw [inter_eq_left.mpr h,inter_univ]⟩
  refine ⟨∅,MeasurableSet.empty,?_⟩
  ext x
  simp only [mem_inter_iff,notMem_empty,and_false,iff_false]
  exact fun ht => h ht.1 ht.2

theorem split_algebra (W : MeasurableSpace Ω) (S : Set (Set Ω)) :
    IsSetAlgebra (splitSets W S) where
  empty_mem := split_old MeasurableSet.empty
  compl_mem := by
    rintro A ⟨ha,t,ht,h⟩
    refine ⟨ha.compl,t,ht,fun C hc => ?_⟩
    obtain ⟨B,hb,he⟩ := h C hc
    refine ⟨Bᶜ,hb.compl,?_⟩
    ext x
    have he' := Set.ext_iff.mp he x
    simp only [mem_inter_iff,mem_compl_iff] at *
    tauto
  union_mem := by
    rintro A B ⟨ha,t,ht,h⟩ ⟨hb,u,hu,k⟩
    refine ⟨ha.union hb,t ∪ u,fun V hv => ?_,fun C hc => ?_⟩
    · exact (Finset.mem_union.mp hv).elim (ht _) (hu _)
    obtain ⟨A',ha',he⟩ := h C fun _ h' => hc _ (Finset.mem_union_left _ h')
    obtain ⟨B',hb',hf⟩ := k C fun _ h' => hc _ (Finset.mem_union_right _ h')
    exact ⟨A' ∪ B',ha'.union hb',by rw [inter_union_distrib_left,he,hf,inter_union_distrib_left]⟩

theorem split_generates (W : MeasurableSpace Ω) (S : Set (Set Ω)) :
    generateFrom (splitSets W S) = W ⊔ generateFrom S := by
  refine le_antisymm (generateFrom_le fun _ h => h.1) (sup_le ?_ ?_)
  · exact fun _ h => measurableSet_generateFrom (split_old h)
  exact generateFrom_le fun _ h => measurableSet_generateFrom (split_new h)

end Pythagorean.Removal

