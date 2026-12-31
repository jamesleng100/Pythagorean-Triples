import Pythagorean.FiniteMean

/-!
# Generic samples of integer tuples

For a fixed constant C we normalize by (N+1)^d and restrict each
coordinate to [-CN,CN]. A generic sample avoids every event of zero
asymptotic density there.
-/

noncomputable section

namespace Pythagorean.Faces

open Finset Filter Concentration
open scoped Classical Topology

abbrev Axes := Bool ⊕ Fin 5
abbrev Tuple (I : Type) := I → ℤ
abbrev Sample (I : Type) := ℕ × Tuple I

def cube (I : Type) [Fintype I] (C N : ℕ) : Finset (Tuple I) :=
  Fintype.piFinset fun _ => Icc (-(↑(C*N:ℕ):ℤ)) (C*N:ℕ)

def total (I : Type) [Fintype I] (N : ℕ) := ((N:ℝ)+1)^Fintype.card I

variable {I : Type} [Fintype I] {C N : ℕ} {x : Tuple I} {A B : Set (Sample I)}

theorem mem_cube : x ∈ cube I C N ↔ ∀ i, |x i| ≤ (C*N:ℕ) := by
  simp only [cube,Fintype.mem_piFinset,mem_Icc,abs_le]

theorem total_pos (I : Type) [Fintype I] (N : ℕ) : 0 < total I N := by
  unfold total
  positivity

def Thin (C : ℕ) (A : Set (Sample I)) :=
  Tendsto (fun N => (∑ x ∈ cube I C N, flag ((N,x) ∈ A)) / total I N) atTop (𝓝 0)

theorem Thin.mono (hb : Thin C B) (hs : A ⊆ B) : Thin C A := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb ?_ ?_
  · exact fun _ => div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (total_pos _ _).le
  intro n
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (total_pos _ _).le
  by_cases ha : (n,x) ∈ A
  · simp [flag,ha,hs ha]
  rw [flag,if_neg ha]
  exact (flag_bounds _).1

theorem Thin.union (ha : Thin C A) (hb : Thin C B) : Thin C (A ∪ B) := by
  unfold Thin at *
  have h := ha.add hb
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun _ => div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (total_pos _ _).le
  intro n
  dsimp only
  rw [← add_div,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (total_pos _ _).le
  by_cases h₁ : (n,x) ∈ A <;> by_cases h₂ : (n,x) ∈ B <;> simp [flag,h₁,h₂]

theorem Thin.empty (I : Type) [Fintype I] (C : ℕ) : Thin C (∅ : Set (Sample I)) := by
  unfold Thin
  simp only [Set.notMem_empty,flag,if_false,sum_const_zero,zero_div]
  exact tendsto_const_nhds

def typical (I : Type) [Fintype I] (C : ℕ) : Filter (Sample I) where
  sets := {A | Thin C Aᶜ}
  univ_sets := by
    change Thin C (Set.univ : Set (Sample I))ᶜ
    simpa using Thin.empty I C
  sets_of_superset := by
    intro A B h hs
    exact Thin.mono h (Set.compl_subset_compl.mpr hs)
  inter_sets := by
    intro A B ha hb
    change Thin C (A ∩ B)ᶜ
    rw [Set.compl_inter]
    exact Thin.union ha hb

theorem generic_sample (h : ¬ Thin C A) :
    ∃ P : Ultrafilter (Sample I), (P : Filter (Sample I)) ≤ typical I C ∧ A ∈ P := by
  let L := typical I C ⊓ 𝓟 A
  have : NeBot L := by
    unfold L
    rw [neBot_iff,Ne,inf_principal_eq_bot]
    change ¬ Thin C Aᶜᶜ
    rwa [compl_compl]
  exact ⟨Ultrafilter.of L,(Ultrafilter.of_le L).trans inf_le_left,
    le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)⟩

end Pythagorean.Faces

