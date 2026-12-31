import Pythagorean.RemovalFactors
import Pythagorean.RemovalExtend

/-!
# The induction on the remaining coordinate sets

Domination is needed separately on each original event factor.
The only analytic input to the induction is the conditional
projection identity after deletion of a maximal set.
-/

noncomputable section

namespace Pythagorean.Removal

open Set MeasureTheory MeasurableSpace
open scoped Classical

variable {Ω I J : Type} {W U : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Finset J → MeasurableSpace Ω} {K : ℝ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Dominates.mono (h : Dominates μ ν K W) (hl : U ≤ W) :
    Dominates μ ν K U := fun _ he => h _ (hl _ he)

def Deletion (μ : Measure Ω) (F : Finset J → MeasurableSpace Ω) :=
  ∀ (D : Finset (Finset J)) (S T : Finset J), Early D → S ∈ D → Last D S → S ⊆ T →
    Projects μ (part F D T) (part F (D.erase S) T) (joined F (D.erase S))

variable [Fintype I] {T : I → Finset J}

theorem transfer_early (hF : Monotone F) (hf : ∀ S, F S ≤ m)
    (hp : Deletion μ F) (hd : ∀ i, Dominates μ ν K (F (T i))) (hk : 0 < K)
    (D : Finset (Finset J)) (he : Early D) : Transfers μ ν (fun i => part F D (T i)) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hn : D.Nonempty
    · obtain ⟨S,hs,hl⟩ := has_last hn
      have hi := ih (D.erase S) (Finset.erase_ssubset hs) (he.erase hl)
      let C := {E : Set Ω | MeasurableSet[F S] E}
      have hc : IsSetAlgebra C := by
        letI : MeasurableSpace Ω := F S
        exact ⟨MeasurableSet.empty,fun _ h => MeasurableSet.compl h,
          fun _ _ h h' => MeasurableSet.union h h'⟩
      have hg : generateFrom C = F S :=
        le_antisymm (generateFrom_le fun _ h => h)
          (fun _ h => measurableSet_generateFrom h)
      intro E hE hv
      refine extend_transfer (A := joined F (D.erase S)) hi (fun i => S ⊆ T i)
        hc (by rw [hg]; exact hf _) (joined_le fun V _ => hf V)
        (fun _ => part_le) (K := K) ?_ hk ?_ E ?_ ?_ hv
      · intro i ht
        rw [hg,← present hs ht]
        exact (hd i).mono (part_mono hF)
      · intro i ht
        rw [hg,← present hs ht]
        exact hp D S (T i) he hs hl ht
      · intro i ht
        rw [hg,← present hs ht]
        exact hE i
      intro i ht
      rw [← absent (D := D) ht]
      exact hE i
    have hD := Finset.not_nonempty_iff_eq_empty.mp hn
    subst D
    simpa [part,joined] using (transfer_bot (I := I) μ ν)

theorem positive_intersection [Fintype J] (hF : Monotone F) (hf : ∀ S, F S ≤ m)
    (hp : Deletion μ F) (hd : ∀ i, Dominates μ ν K (F (T i))) (hk : 0 < K) :
    Transfers μ ν (fun i => F (T i)) := by
  have he : Early (Finset.univ : Finset (Finset J)) := fun _ _ _ _ => Finset.mem_univ _
  have hh (U : Finset J) : part F Finset.univ U = F U :=
    le_antisymm (part_mono hF) (part_member (Finset.mem_univ U) Subset.rfl)
  simpa only [hh] using transfer_early hF hf hp hd hk Finset.univ he

end Pythagorean.Removal

