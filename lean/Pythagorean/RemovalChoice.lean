import Pythagorean.RemovalLoss

/-!
# Selecting a single cell for all active constraints
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace Finset
open scoped Classical symmDiff

variable {Ω I : Type} [m : MeasurableSpace Ω] [Fintype I] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {B : Set Ω}
    {E : I → Set Ω} {W : I → MeasurableSpace Ω} {S : Set (Set Ω)} {K r : ℝ}

omit [IsFiniteMeasure μ] in
theorem positive_cell (hb : MeasurableSet B) (he : ∀ i, MeasurableSet (E i))
    {t : Finset (Set Ω)} (hc : ∀ w : Words t, MeasurableSet (cell w))
    (h : (∑ i, ∑ w : Words t, ν.real (lost μ (W i) r (cell w) (E i))) <
      ν.real (B ∩ ⋂ i, E i)) :
    ∃ w : Words t, 0 < ν.real (B ∩ ⋂ i, good μ (W i) r (cell w) (E i)) := by
  by_contra! hn
  rw [← cell_sum hc (hb.inter (MeasurableSet.iInter he)),sum_comm] at h
  apply h.not_ge
  apply sum_le_sum
  intro w _
  let U := fun i => lost μ (W i) r (cell w) (E i)
  let V := B ∩ ⋂ i, good μ (W i) r (cell w) (E i)
  have hs : cell w ∩ (B ∩ ⋂ i, E i) ⊆ V ∪ ⋃ i, U i := by
    rintro x ⟨hx,hB,hE⟩
    by_cases h' : ∀ i, x ∈ good μ (W i) r (cell w) (E i)
    · exact Or.inl ⟨hB,mem_iInter.mpr h'⟩
    obtain ⟨i,hi⟩ := not_forall.mp h'
    exact Or.inr (mem_iUnion.mpr ⟨i,hx,mem_iInter.mp hE i,hi⟩)
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
  simpa only [zero_add] using add_le_add (hn w) (measureReal_iUnion_fintype_le (μ := ν) U)

theorem common_good_cell (hs : IsSetAlgebra S)
    (hm : ∀ i, W i ⊔ generateFrom S ≤ m) (hS : generateFrom S ≤ m)
    (hd : ∀ i, Dominates μ ν K (W i ⊔ generateFrom S)) (hk : 0 < K)
    (hb : MeasurableSet B) (he : ∀ i, MeasurableSet[W i ⊔ generateFrom S] (E i))
    (hr : 0 ≤ r) (hp : 0 < ν.real (B ∩ ⋂ i, E i)) :
    ∃ C ∈ S, 0 < ν.real (B ∩ ⋂ i, good μ (W i) r C (E i)) := by
  let v := ν.real (B ∩ ⋂ i, E i)
  let M := (Fintype.card I : ℝ) * (K * (1+r))
  have hM : 0 ≤ M := by unfold M; positivity
  have hv : 0 < v := hp
  have hε : 0 < v/(M+1) := by positivity
  obtain ⟨t,F,ht,hF,herr,hV⟩ := common_cells μ hs W hm E he hε
  have hc (w : Words t) : MeasurableSet[generateFrom S] (cell w) :=
    measurableSet_generateFrom (cell_mem hs ht w)
  have hh (i) : (∑ w : Words t, ν.real (lost μ (W i) r (cell w) (E i))) ≤
      K * ((1+r) * (v/(M+1))) :=
    (total_loss (hm i) (hd i) hk.le hr (he i) (hF i) hc (hV i)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (herr i).le (by positivity)) hk.le)
  have ht' : (∑ _i : I, K * ((1+r) * (v/(M+1)))) < v := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc K,← mul_assoc]
    change M * (v / (M+1)) < v
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨w,hw⟩ := positive_cell hb (fun i => hm i _ (he i)) (fun w => hS _ (hc w))
    ((sum_le_sum (fun i _ => hh i)).trans_lt ht')
  exact ⟨cell w,cell_mem hs ht w,hw⟩

end Pythagorean.Removal

