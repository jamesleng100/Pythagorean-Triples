import Pythagorean.RemovalAlgebra

/-!
# One finite partition for a list of approximations
-/

noncomputable section

namespace Pythagorean.Removal

open MeasureTheory MeasurableSpace Set Function
open scoped Classical symmDiff

variable {Ω I : Type} {S : Set (Set Ω)}

abbrev Words (t : Finset (Set Ω)) := t → Bool

def word (t : Finset (Set Ω)) (x : Ω) : Words t := fun u => decide (x ∈ u.val)

def cell {t : Finset (Set Ω)} (w : Words t) := {x | word t x = w}

theorem cell_decides {t : Finset (Set Ω)} (w : Words t) : decides (cell w) t := by
  intro U hu
  let u : t := ⟨U,hu⟩
  by_cases h : w u = true
  · left
    intro x hx
    have he : word t x u = true := (congrFun hx u).trans h
    exact of_decide_eq_true he
  right
  intro x hx h'
  exact h ((congrFun hx u).symm.trans (decide_eq_true h'))

theorem cell_mem (hs : IsSetAlgebra S) {t : Finset (Set Ω)} (ht : ∀ U ∈ t, U ∈ S)
    (w : Words t) : cell w ∈ S := by
  let D := fun u : t => if w u then u.val else u.valᶜ
  have he : cell w = ⋂ u ∈ (Finset.univ : Finset t), D u := by
    ext x
    simp only [cell,mem_ofPred_eq,funext_iff,mem_iInter,Finset.mem_univ,forall_const]
    apply forall_congr'
    intro u
    cases h : w u <;> simp [word,D,h]
  rw [he]
  refine hs.biInter_mem _ (fun u _ => ?_)
  unfold D
  split
  · exact ht _ u.property
  exact hs.compl_mem (ht _ u.property)

variable [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem cell_sum {t : Finset (Set Ω)} (h : ∀ w : Words t, MeasurableSet (cell w))
    {A : Set Ω} (ha : MeasurableSet A) :
    (∑ w : Words t, μ.real (cell w ∩ A)) = μ.real A := by
  have he : (⋃ w : Words t, cell w ∩ A) = A := by
    ext x
    exact ⟨by intro hx; obtain ⟨_,_,hh⟩ := mem_iUnion.mp hx; exact hh,
      fun hx => mem_iUnion.mpr ⟨word t x,rfl,hx⟩⟩
  have hd : Pairwise (Disjoint on fun w : Words t => cell w ∩ A) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij ((show word t x = i from hi.1).symm.trans hj.1)
  rw [← measureReal_iUnion_fintype hd (fun w => (h w).inter ha),he]

theorem common_cells [Fintype I] (μ : Measure Ω) [IsFiniteMeasure μ]
    (_hs : IsSetAlgebra S) (W : I → MeasurableSpace Ω)
    (hm : ∀ i, W i ⊔ generateFrom S ≤ m)
    (A : I → Set Ω) (ha : ∀ i, MeasurableSet[W i ⊔ generateFrom S] (A i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (t : Finset (Set Ω)) (B : I → Set Ω), (∀ U ∈ t, U ∈ S) ∧
      (∀ i, MeasurableSet (B i)) ∧ (∀ i, μ.real (B i ∆ A i) < ε) ∧
      ∀ i (w : Words t), ∃ V : Set Ω, MeasurableSet[W i] V ∧ cell w ∩ B i = cell w ∩ V := by
  have hx (i) : ∃ B ∈ splitSets (W i) S, μ.real (B ∆ A i) < ε :=
    approximate μ (split_algebra _ _) (by rw [split_generates]; exact hm i)
      (by rw [split_generates]; exact ha i) he
  choose B hb herr using hx
  choose T hT hV using fun i => (hb i).2
  refine ⟨Finset.univ.biUnion T,B,?_,fun i => hm i _ (hb i).1,herr,?_⟩
  · intro U hu
    obtain ⟨i,_,hu'⟩ := Finset.mem_biUnion.mp hu
    exact hT i _ hu'
  exact fun i w => hV i _ fun U hu => cell_decides w U
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩)

end Pythagorean.Removal

