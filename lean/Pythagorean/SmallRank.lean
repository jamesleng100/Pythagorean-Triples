import Pythagorean.SmallSample

/-!
# Rank upper bound for a family with many disjoint recovery pairs
-/

noncomputable section

namespace Pythagorean.Recovery

open Set Module Submodule

variable {I J K V : Type} [Fintype I] [Fintype J] [Field K] [AddCommGroup V] [Module K V]
  {v : I → V} {a b : I → J → I}

def Recovers (K : Type) [Field K] [Module K V] (v : I → V) (a b : I → J → I) : Prop :=
  ∀ i j, ∀ W : Submodule K V, v (a i j) ∈ W → v (b i j) ∈ W → v i ∈ W

omit [Fintype I] [Fintype J] in
theorem Recovers.spans (h : Recovers K v a b) (S : Finset I)
    (hs : ∀ i, i ∈ S ∨ ∃ j, a i j ∈ S ∧ b i j ∈ S) :
    span K (range v) = span K (range (fun i : S => v i.val)) := by
  have hm (i : I) (hi : i ∈ S) : v i ∈ span K (range (fun i : S => v i.val)) :=
    subset_span ⟨⟨i,hi⟩,rfl⟩
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases hs i with hi | ⟨j,ha,hb⟩
    · exact hm i hi
    · exact h i j _ (hm _ ha) (hm _ hb)
  · apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩

theorem Recovers.small_rank (h : Recovers K v a b) (hm : ∀ i, Matching (a i) (b i))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (finrank K (span K (range v)) : ℝ) ≤
      (Fintype.card I : ℝ) * (t + (1-t^2)^(Fintype.card J)) := by
  classical
  obtain ⟨S,hS,hs⟩ := small_set hm ht ht'
  rw [h.spans S hs]
  apply le_trans _ hS
  have hb : finrank K (span K (range fun i : S => v i.val)) ≤ Fintype.card S :=
    finrank_range_le_card (R := K) _
  rw [Fintype.card_coe] at hb
  exact_mod_cast hb

open Filter Topology

/-- A fixed sampling rate is chosen first. The number of disjoint pairs
    is then made sufficiently large. -/
theorem choose_rate {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : ℝ) (n : ℕ), 0 < t ∧ t < 1 ∧ t + (1-t^2)^n < ε := by
  let t := min (ε/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h : Tendsto (fun n : ℕ => (1-t^2)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith) (by nlinarith)
  have h₀ : 0 < ε-t := by linarith [show t ≤ ε/2 from min_le_left _ _]
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds h₀)).exists
  exact ⟨t,n,ht,ht',by linarith⟩

end Pythagorean.Recovery
