import Mathlib

/-!
# A finite partition of unity for balls of varying radii
-/

noncomputable section

namespace Pythagorean.Drift

open Finset Metric

theorem local_weights {K : Type} [MetricSpace K] [CompactSpace K] {r : K → ℝ}
    (hr : ∀ x, 0 < r x) :
    ∃ (s : Finset K) (f : K → C(K,ℝ)),
      (∀ x y, 0 ≤ f x y) ∧ (∀ x y, 0 < f x y → dist y x < r x) ∧
      ∀ y, ∑ x ∈ s, f x y = 1 := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun y _ => Set.mem_iUnion.mpr ⟨y,mem_ball_self (hr y)⟩)
  let w := fun x y => max (r x - dist y x) 0
  let W := fun y => ∑ x ∈ s, w x y
  have hw (x y) : 0 ≤ w x y := le_max_right _ _
  have hW (y) : 0 < W y := by
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    exact lt_of_lt_of_le ((sub_pos.mpr (mem_ball.mp hy)).trans_le (le_max_left _ _))
      (single_le_sum (f := fun z => w z y) (fun z _ => hw z y) hx)
  have hc (x) : Continuous (w x) := by unfold w; fun_prop
  have hC : Continuous W := continuous_finsetSum _ (fun x _ => hc x)
  let f : K → C(K,ℝ) := fun x => ⟨fun y => w x y / W y,
    (hc x).div hC (fun y => (hW y).ne')⟩
  refine ⟨s,f,fun x y => div_nonneg (hw x y) (hW y).le,?_,?_⟩
  · intro x y hy
    by_contra! hd
    have he : w x y = 0 := max_eq_right (sub_nonpos.mpr hd)
    simp [f,he] at hy
  intro y
  simp only [f,ContinuousMap.coe_mk,← sum_div]
  exact div_self (hW y).ne'

end Pythagorean.Drift

