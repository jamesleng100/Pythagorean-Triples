import Pythagorean.EnergyTail

/-!
# Sending the grid size to infinity before the prime cutoff
-/

noncomputable section

namespace Pythagorean.Concentration

open Finset Sieve Filter
open scoped Topology

variable {χ : D →* Circle}

theorem big_tendsto (h : SmallDiscrepancy χ) :
    Tendsto (fun N => expense (angle χ) (big N)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y,hh⟩ := cost_small (angle_summable h) hε
  filter_upwards [root_tendsto.eventually (eventually_ge_atTop Y)] with N hn
  have hp : 0 ≤ expense (angle χ) (big N) := sum_nonneg fun _ _ => cost_nonneg _ _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact hh _ fun _ hm => ⟨(band_member.mp hm).1,hn.trans_lt (band_member.mp hm).2.1⟩

theorem edge_big (h : SmallDiscrepancy χ) (g : Grid) :
    Tendsto (fun N => (6*Real.pi^2+4) * edge N +
      (1152*packing g.size) * expense (angle χ) (big N)) atTop (𝓝 0) := by
  have he : Tendsto edge atTop (𝓝 0) := boundary_limit
  simpa only [mul_zero,add_zero] using
    (he.const_mul (6*Real.pi^2+4)).add ((big_tendsto h).const_mul (1152*packing g.size))

theorem error_small (h : SmallDiscrepancy χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ Y ≥ B, ∀ g : Grid, g.Q = modulus Y → ∀ᶠ N in atTop,
      ∀ f : ShapeForm, avg (fun x : Grid.Square N => f.error χ g Y x) ≤ ε := by
  have hp : 0 < ε^2 / 40 := by positivity
  obtain ⟨b,hb⟩ := cost_small (angle_summable h) hp
  refine ⟨max b 2,fun Y hY g hg => ?_⟩
  filter_upwards [root_tendsto.eventually (eventually_ge_atTop Y),
    eventually_ge_atTop (2*g.size^2),
    (edge_big h g).eventually (gt_mem_nhds (by positivity : 0 < ε^2/2))] with N hr hn he f
  have hy := (max_le_iff.mp hY).2
  have hs : expense (angle χ) (band Y (root N)) < ε^2 / 40 :=
    hb _ fun _ hm => ⟨(band_member.mp hm).1,
      (max_le_iff.mp hY).1.trans_lt (band_member.mp hm).2.1⟩
  have hh := f.error_bound χ hg hy (hn.trans (Nat.le_succ N)) hr
  apply le_of_sq_le_sq _ hε.le
  refine hh.trans ?_
  change (6*Real.pi^2+4) * edge N + (1152*packing g.size) * expense (angle χ) (big N) <
    ε^2/2 at he
  linarith

theorem ratio_chord (a b c d : Circle) :
    ‖((a/b:Circle) : ℂ) - ((c/d:Circle) : ℂ)‖ ≤ ‖(a:ℂ) - c‖ + ‖(b:ℂ) - d‖ := by
  rw [Circle.coe_div,Circle.coe_div,div_sub_div _ _ (by simp) (by simp),
    norm_div,norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one,div_one]
  rw [show (a:ℂ)*d - b*c = ((a:ℂ)-c)*d + c*((d:ℂ)-b) by ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,mul_one,one_mul,norm_sub_rev (d:ℂ)]

end Pythagorean.Concentration

