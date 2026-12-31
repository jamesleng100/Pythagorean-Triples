import Pythagorean.ShiftBox

/-!
# Comparing box probabilities and the normalization for generic samples
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Concentration Filter Finset
open scoped Classical Topology

variable {I : Type} [Fintype I] {C : ℕ} {A : Set (Sample I)}

def occurrence (C : ℕ) (A : Set (Sample I)) (n : ℕ) :=
  avg fun x : Box I C n => flag ((n,x.val) ∈ A)

def clipped (C : ℕ) (A : Set (Sample I)) : Set (Sample I) :=
  {p | p.2 ∈ cube I C p.1 ∧ p ∈ A}

theorem occurrence_nonneg (C : ℕ) (A : Set (Sample I)) (n : ℕ) :
    0 ≤ occurrence C A n := avg_nonneg fun _ => (flag_bounds _).1

theorem occurrence_ratio (C : ℕ) (A : Set (Sample I)) (n : ℕ) :
    occurrence C A n =
      (∑ x ∈ cube I C n, flag ((n,x) ∈ A)) / (Fintype.card (Box I C n) : ℝ) := by
  rw [occurrence,avg,Finset.sum_coe_sort _ (fun x => flag ((n,x) ∈ A))]

theorem thin_frequency (hc : 1 ≤ C) (h : Thin C A) :
    Tendsto (occurrence C A) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (occurrence_nonneg C A) ?_
  intro n
  rw [occurrence_ratio]
  exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ => (flag_bounds _).1)
    (total_pos _ _) (box_lower I n hc)

theorem frequent (h : ¬ Thin C A) :
    ∃ (P : Ultrafilter ℕ) (ε : ℝ), (P : Filter ℕ) ≤ atTop ∧ 0 < ε ∧
      ∀ᶠ n in (P : Filter ℕ), ε ≤ occurrence (C+1) (clipped C A) n := by
  let f := occurrence (C+1) (clipped C A)
  have hf : ¬ Tendsto f atTop (𝓝 0) := by
    intro ht
    have hl := ht.const_mul (volume I (C+1))
    rw [mul_zero] at hl
    refine h (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (total_pos _ _).le) ?_)
    intro n
    have he : (∑ x ∈ cube I C n, flag ((n,x) ∈ A)) =
        ∑ x ∈ cube I (C+1) n, flag ((n,x) ∈ clipped C A) := by
      rw [fiber_card,fiber_card]
      refine congrArg (fun s : Finset (Tuple I) => (s.card : ℝ)) (Finset.ext fun x => ?_)
      constructor
      · intro hx
        obtain ⟨hb,ha⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨box_increase (Nat.le_succ _) hb,hb,ha⟩
      intro hx
      have h' : (n,x) ∈ clipped C A := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨h'.1,h'.2⟩
    change (∑ x ∈ cube I C n, flag ((n,x) ∈ A)) / total I n ≤
      volume I (C+1) * occurrence (C+1) (clipped C A) n
    rw [he,occurrence_ratio,← mul_div_assoc,div_le_div_iff₀ (total_pos _ _) (by positivity)]
    rw [mul_comm (volume _ _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (box_upper _ _ _) (sum_nonneg fun _ _ => (flag_bounds _).1)
  have hx : ∃ ε : ℝ, 0 < ε ∧ ¬ (∀ᶠ n in atTop, f n < ε) := by
    by_contra! hn
    apply hf
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hn ε he] with n hn'
    rwa [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ f n from occurrence_nonneg _ _ _)]
  obtain ⟨ε,he,hh⟩ := hx
  let L := atTop ⊓ 𝓟 {n | ε ≤ f n}
  have : NeBot L := by
    unfold L
    rw [neBot_iff,Ne,inf_principal_eq_bot]
    exact fun h' => hh ((show ∀ᶠ n in atTop, ¬ ε ≤ f n from h').mono fun _ => lt_of_not_ge)
  exact ⟨Ultrafilter.of L,ε,(Ultrafilter.of_le L).trans inf_le_left,he,
    le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)⟩

end Pythagorean.Faces.Shift

