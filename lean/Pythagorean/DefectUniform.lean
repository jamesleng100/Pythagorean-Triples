import Pythagorean.DefectPattern

/-!
# Uniform integer coordinates for a bounded number of possible defects
-/

noncomputable section

namespace Pythagorean.Deviations

open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem spanning (S : Pattern I) :
    ∃ s : Finset (I → ℝ), ↑s ⊆ solutions S ∧
      Submodule.span ℝ (solutions S) = Submodule.span ℝ (s : Set (I → ℝ)) :=
  (Submodule.fg_span_iff_fg_span_finset_subset _).mp (IsNoetherian.noetherian _)

theorem zero_solution (S : Pattern I) : (0 : I → ℝ) ∈ solutions S :=
  ⟨fun _ _ => rfl,fun _ => ⟨0,Int.cast_zero.symm⟩⟩

theorem uniform_vectors (I : Type) [Fintype I] :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ d : I → ℝ,
      ∃ (v : Fin k → I → ℝ) (a : Fin k → ℝ),
        (∀ j, v j ∈ solutions (relations d)) ∧ (∀ j i, |v j i| ≤ C) ∧
        ∀ i, ∑ j, a j * v j i = d i := by
  choose s hs he using fun S : Pattern I => spanning S
  let T := univ.biUnion s
  let k := Fintype.card ↥T
  let e : Fin k ≃ ↥T := (Fintype.equivFin ↥T).symm
  obtain ⟨B,hB⟩ := (Set.finite_range (fun x : Fin k × I => |(e x.1).val x.2|)).bddAbove
  refine ⟨k,max B 0,le_max_right _ _,fun d => ?_⟩
  let S := relations d
  let v := fun j => if (e j).val ∈ solutions S then (e j).val else 0
  have hv (j) : v j ∈ solutions S := by
    unfold v
    split
    · assumption
    exact zero_solution _
  have ht : (s S : Set (I → ℝ)) ⊆ Set.range v := by
    intro y hy
    have hy' : y ∈ T := mem_biUnion.mpr ⟨S,mem_univ _,hy⟩
    refine ⟨e.symm ⟨y,hy'⟩,?_⟩
    simp only [v,e.apply_symm_apply,if_pos (hs S hy)]
  have ha : d ∈ Submodule.span ℝ (Set.range v) := by
    apply Submodule.span_mono ht
    rw [← he S]
    exact in_span d
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ha
  refine ⟨v,a,hv,fun j i => ?_,fun i => ?_⟩
  · unfold v
    split
    · exact (hB (Set.mem_range_self (j,i))).trans (le_max_left _ _)
    simpa only [Pi.zero_apply,abs_zero] using le_max_right B 0
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun ha i

end Pythagorean.Deviations

