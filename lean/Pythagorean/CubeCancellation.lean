import Pythagorean.CubePrefixes
import Pythagorean.CubeRotated
import Pythagorean.CubeSlot

/-!
# Cancellation for the rotated linear test from aperiodicity on progressions
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Filter Finset
open scoped Topology

def ResidueMeans : Prop :=
  ∀ χ : D →* Circle, ¬ Pretends χ → ∀ Q : ℕ, 0 < Q → ∀ a : ℕ,
    Tendsto (fun n : ℕ => partialSum (byResidue χ Q a) n / (n:ℂ)) atTop (𝓝 0)

theorem ResidueMeans.chunks (h : ResidueMeans) (χ : D →* Circle) (hn : ¬ Pretends χ)
    {Q : ℕ} (hQ : 0 < Q) (b : ℕ) {α : ℝ} (ha : 0 < α) :
    ∀ᶠ N : ℕ in atTop, ∀ r : Cells Q b,
      ‖∑ n ∈ chunk N Q b r, phaseAt χ n‖ < α * N := by
  refine eventually_all.mpr fun r => ?_
  filter_upwards [prefix_small (h χ hn Q hQ r.1.val) (by positivity : 0 < α / 2)] with N hN
  obtain ⟨m,l,hm,hl,he⟩ := chunk_difference (N := N) r χ
  rw [he]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hN m hm) (hN l hl)).trans_eq (by ring))

theorem Structure.linear (h : Structure) (hr : ResidueMeans) : LinearCancellation := by
  intro χ hn g p q t u hpq
  have hs := independent t u hpq
  obtain ⟨a⟩ := factor_axis (Separate_nonzero hs designated)
  have ht (j : Eight) (hj : j ∈ univ.erase designated) :
      det (forms t u designated) (forms t u j) ≠ 0 :=
    hs _ _ (Ne.symm (mem_erase.mp hj).1)
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  obtain ⟨Q,b,α,hQ,_,ha,he⟩ := h.integral_detect a _ _ ht hd
  filter_upwards [eventually_ge_atTop g.size,he,a.tendsto_extent.eventually
    (hr.chunks χ hn hQ b ha)] with N hN hh hl
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos _),div_lt_iff₀ (scale_pos _),linear_corr t u χ hN]
  by_contra! hge
  obtain ⟨r,hc⟩ := hh χ (gridWeight χ g N) (fun j _ => grid_weight_bound χ g N j) hge
  exact hc.not_gt ((hl r).trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (a.extent_bounds N).2) ha.le))

end Pythagorean.Cube

