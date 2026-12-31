import Pythagorean.InvariantDistribution

/-!
# A uniform overlap bound from positive mass in every compact image
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set TopologicalSpace Function

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι} {r : Param → D} {E : Set Param}

def Overlap (E : Set Param) (r : Param → D) (n : ℕ) : Prop :=
  ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (η : D →* G) (C : Set G), IsClosed C → E ⊆ (η ∘ r) ⁻¹' C →
    ∀ q : Fin n → D, ∃ i j, i ≠ j ∧ ∃ x, η (q i) * x ∈ C ∧ η (q j) * x ∈ C

theorem CompactTest.overlap (h : CompactTest u P r) (he : ¬ Rare u P E) :
    ∃ n : ℕ, 0 < n ∧ Overlap E r n := by
  obtain ⟨ε,hε,h'⟩ := h.closed he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  refine ⟨n,by exact_mod_cast hn',?_⟩
  intro G _ _ _ _ _ η C hc hs q
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨μ,hμ,hl⟩ := h' η
  let B := fun i => (fun x => η (q i) * x) ⁻¹' C
  by_contra hne
  have hd : Pairwise (Disjoint on B) :=
    fun i j hij => Set.disjoint_left.mpr fun x hx hy => hne ⟨i,j,hij,x,hx,hy⟩
  have hm (i) : MeasurableSet (B i) := (hμ (q i)).measurable hc.measurableSet
  have heq (i) : (μ : Measure G).real (B i) = (μ : Measure G).real C :=
    congrArg ENNReal.toReal ((hμ (q i)).measure_preimage hc.measurableSet.nullMeasurableSet)
  have hb : (μ : Measure G).real (⋃ i, B i) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [measureReal_iUnion_fintype hd hm] at hb
  simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  exact ((div_lt_iff₀ hε).mp hn).not_ge
    ((mul_le_mul_of_nonneg_left (hl C hc hs) hn'.le).trans hb)

end Pythagorean
