import Pythagorean.RemovalCells
import Pythagorean.RemovalGood

/-!
# The loss on a finite partition
-/

noncomputable section

namespace Pythagorean.Removal

open Set Filter MeasureTheory MeasurableSpace
open scoped symmDiff Classical

variable {Ω : Type} {W : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ]
    {E C V B : Set Ω} {r K : ℝ}

def lost (μ : Measure Ω) (W : MeasurableSpace Ω) (r : ℝ) (C E : Set Ω) :=
  C ∩ (E \ good μ W r C E)

theorem lost_bound (hw : W ≤ m) (hc : MeasurableSet C) (he : MeasurableSet E)
    (hr : 0 ≤ r) (hv : MeasurableSet[W] V) (h : C ∩ B = C ∩ V) :
    μ.real (lost μ W r C E) ≤ (1+r) * μ.real (C ∩ (B ∆ E)) := by
  let L := V \ good μ W r C E
  have hl : MeasurableSet[W] L := hv.diff (good_measurable _ _ _ _ _)
  have hh : μ.real (C ∩ L) ≤ r * μ.real ((C \ E) ∩ L) :=
    bad_bound hw hc he hl fun _ hx => hx.2
  have h₁ : lost μ W r C E ⊆ C ∩ (B ∆ E) ∪ C ∩ L := by
    rintro x ⟨hx,hx',hx''⟩
    by_cases hb : x ∈ B
    · exact Or.inr ⟨hx,(h.subset ⟨hx,hb⟩).2,hx''⟩
    exact Or.inl ⟨hx,Or.inr ⟨hx',hb⟩⟩
  have h₂ : (C \ E) ∩ L ⊆ C ∩ (B ∆ E) := by
    rintro x ⟨⟨hx,hn⟩,hv',_⟩
    exact ⟨hx,Or.inl ⟨(h.symm.subset ⟨hx,hv'⟩).2,hn⟩⟩
  rw [add_mul,one_mul]
  exact (measureReal_mono h₁).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (hh.trans (mul_le_mul_of_nonneg_left (measureReal_mono h₂) hr))))

def Dominates (μ ν : Measure Ω) (K : ℝ) (W : MeasurableSpace Ω) :=
  ∀ E, MeasurableSet[W] E → ν.real E ≤ K * μ.real E

theorem total_loss {U : MeasurableSpace Ω} (hm : W ⊔ U ≤ m)
    (hd : Dominates μ ν K (W ⊔ U)) (hk : 0 ≤ K)
    (hr : 0 ≤ r) (he : MeasurableSet[W ⊔ U] E) (hb : MeasurableSet B)
    {t : Finset (Set Ω)} (hc : ∀ w : Words t, MeasurableSet[U] (cell w))
    (hv : ∀ w : Words t, ∃ V, MeasurableSet[W] V ∧ cell w ∩ B = cell w ∩ V) :
    (∑ w : Words t, ν.real (lost μ W r (cell w) E)) ≤ K * ((1+r) * μ.real (B ∆ E)) := by
  have hu : U ≤ W ⊔ U := le_sup_right
  have hw : W ≤ W ⊔ U := le_sup_left
  have hc' (w : Words t) := hm _ (hu _ (hc w))
  rw [← cell_sum hc' (hb.symmDiff (hm _ he)),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  obtain ⟨V,hV,h⟩ := hv w
  have hl : MeasurableSet[W ⊔ U] (lost μ W r (cell w) E) :=
    (hu _ (hc w)).inter (he.diff (hw _ (good_measurable _ _ _ _ _)))
  exact (hd _ hl).trans (mul_le_mul_of_nonneg_left
    (lost_bound (hw.trans hm) (hc' w) (hm _ he) hr hV h) hk)

end Pythagorean.Removal

