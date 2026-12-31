import Pythagorean.RemovalDrop

/-!
# Transferring positivity through one shared factor
-/

noncomputable section

namespace Pythagorean.Removal

open MeasureTheory MeasurableSpace Set
open scoped Classical

variable {Ω I : Type} {A : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W : I → MeasurableSpace Ω} {S : Set (Set Ω)} {K : ℝ}

def Transfers (μ ν : Measure Ω) (W : I → MeasurableSpace Ω) :=
  ∀ E : I → Set Ω, (∀ i, MeasurableSet[W i] (E i)) →
    0 < ν.real (⋂ i, E i) → 0 < μ.real (⋂ i, E i)

theorem transfer_bot (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Transfers μ ν (fun _ : I => ⊥) := by
  intro E he hv
  have hh (i) : E i = univ := by
    rcases measurableSet_bot_iff.mp (he i) with h|h
    · have ht : (⋂ i, E i) = ∅ := eq_empty_of_subset_empty
        ((iInter_subset E i).trans h.subset)
      simp [ht] at hv
    exact h
  simp [hh]

omit m in
theorem divide_events (P : I → Prop) (E : I → Set Ω) :
    (⋂ i, E i) = (⋂ i : {i // ¬ P i}, E i.val) ∩ (⋂ i : Subtype P, E i.val) := by
  ext x
  simp only [mem_iInter,mem_inter_iff]
  exact ⟨fun h => ⟨fun i => h i.val,fun i => h i.val⟩,fun h i => by
    by_cases hi : P i
    · exact h.2 ⟨i,hi⟩
    exact h.1 ⟨i,hi⟩⟩

theorem extend_transfer [Fintype I] (ht : Transfers μ ν W)
    (P : I → Prop) (hs : IsSetAlgebra S) (hS : generateFrom S ≤ m)
    (hA : A ≤ m) (hw : ∀ i, W i ≤ A)
    (hd : ∀ i, P i → Dominates μ ν K (W i ⊔ generateFrom S)) (hk : 0 < K)
    (hp : ∀ i, P i → Projects μ (W i ⊔ generateFrom S) (W i) A)
    (E : I → Set Ω) (ha : ∀ i, P i → MeasurableSet[W i ⊔ generateFrom S] (E i))
    (hi : ∀ i, ¬P i → MeasurableSet[W i] (E i)) (hv : 0 < ν.real (⋂ i, E i)) :
    0 < μ.real (⋂ i, E i) := by
  by_cases hne : Nonempty (Subtype P)
  · let : Nonempty (Subtype P) := hne
    let B := ⋂ i : {i // ¬ P i}, E i.val
    have hb : MeasurableSet[A] B := MeasurableSet.iInter fun i => hw _ _ (hi _ i.property)
    rw [divide_events P E] at hv ⊢
    obtain ⟨F,hF,h₁,h₂⟩ := drop_shared (W := fun i : Subtype P => W i.val)
      (E := fun i => E i.val) hs hS hA (fun i => hw i.val)
      (fun i => hd i.val i.property) hk (fun i => hp i.val i.property)
      hb (fun i => ha i.val i.property) hv
    apply h₂
    let G := fun i => if h : P i then F ⟨i,h⟩ else E i
    have he : (⋂ i, G i) = B ∩ ⋂ i, F i := by
      rw [divide_events P G]
      have h₃ (i : {i // ¬P i}) : G i.val = E i.val := dif_neg i.property
      have h₄ (i : Subtype P) : G i.val = F i := dif_pos i.property
      simp only [h₃,h₄,B]
    rw [← he] at h₁ ⊢
    refine ht G (fun i => ?_) h₁
    unfold G
    split
    · exact hF _
    next h => exact hi _ h
  exact ht E (fun i => hi i fun h => hne ⟨⟨i,h⟩⟩) hv

end Pythagorean.Removal

