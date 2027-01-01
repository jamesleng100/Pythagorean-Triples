import Pythagorean.DriftAnalytic
import Pythagorean.DriftRigidity

/-!
# Reading the logarithmic coefficient and the row differences at one endpoint
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Infinitesimal Set Filter
open scoped Topology

variable {p q : ℕ} {t : Turn p} {u : Turn q} {β a b c d : ℝ}

theorem vanish_log (hu : lower t ∈ Ioo (lower u) (upper u))
    (he : ∀ᶠ r in 𝓝[>] (lower t), angular t β a b r = angular u β c d r) :
    β = 0 := by
  let w := fun x => lower t + x
  let f := fun x => angular u β c d (w x) - smooth t β a b (w x)
  let g := fun x => front t (w x) * β
  have hw : AnalyticAt ℝ w 0 := analyticAt_const.add analyticAt_id
  have hw₀ : w 0 = lower t := add_zero _
  have hx : 0 < X t (w 0) := by rw [hw₀]; exact X_lower t
  have hy : Y t (w 0) = 0 := by rw [hw₀,Y_lower]
  have hf : AnalyticAt ℝ f 0 :=
    ((angular_analytic u β c d (show w 0 ∈ Ioo _ _ by rw [hw₀]; exact hu)).comp hw).sub
      ((smooth_analytic t β a b hx (by rwa [hy,sub_zero]) (by rwa [hy,add_zero])).comp hw)
  have hg : AnalyticAt ℝ g 0 := ((front_analytic t hx).comp hw).mul analyticAt_const
  have hm : Tendsto w (𝓝[>] 0) (𝓝[>] (lower t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← hw₀]
      exact hw.continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x)
    exact lt_add_of_pos_right _ h
  have hh : g 0 = 0 := by
    apply log_coefficient hf hg (a_pos t)
    filter_upwards [hm.eventually he] with x h
    change angular u β c d (w x) - smooth t β a b (w x) = _
    rw [← h,angular_split]
    simp only [w,g,rate_at_boundary,Y_shift]
    ring
  change front t (w 0) * β = 0 at hh
  rw [hw₀] at hh
  exact (mul_eq_zero.mp hh).resolve_left (front_pos t).ne'

theorem angular_rigidity (hu : lower t ∈ Ioo (lower u) (upper u))
    (ht : lower t < upper t)
    (he : ∀ᶠ r in 𝓝[>] (lower t), angular t β a b r = angular u β c d r) :
    β = 0 ∧ rowSize a b c d = 0 := by
  have hb := vanish_log hu he
  refine ⟨hb,rigid_rows hu ht ?_⟩
  simpa only [angular,hb,zero_mul,add_zero] using he

end Pythagorean.Drift

