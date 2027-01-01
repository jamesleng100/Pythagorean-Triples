import Pythagorean.JointComparison
import Pythagorean.JointWindow

/-!
# Conditional cancellation for a nonlocal second character
-/

noncomputable section

namespace Pythagorean

open Filter Spectrum Successive Sieve
open scoped Topology

namespace Joint

variable {χ ψ η : D →* Circle}

theorem low_oscillation (χ : D →* Circle) (h : LocalCharacter η)
    (z : Five → Circle) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in five, ∀ x y, ‖(low χ η z i (refresh i x y):ℂ) - low χ η z i x‖ ≤ ε := by
  filter_upwards [local_refresh h he] with i hi x y
  rw [norm_sub_rev]
  simp only [low,refresh_low,Circle.coe_mul]
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul,mul_one]
  exact (hi x y).le

theorem pretentious_conditional (hχ : Pretends χ) (hψ : Pretends ψ) (hn : ¬LocalCharacter ψ) :
    Tendsto (fun i => conditional i (test χ ψ)) five (𝓝 0) := by
  obtain ⟨α,hα,ha⟩ := hχ
  obtain ⟨β,hβ,hb⟩ := hψ
  obtain ⟨z,hz⟩ := first_model ha
  obtain ⟨w,hw⟩ := second_model hβ hb
  have hm := (middle_mean_zero (local_discrepancies hn hβ)).norm
  unfold Models at hz hw
  have ht := (hz.add hw).add hm
  rw [norm_zero,add_zero,add_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [low_oscillation χ hα z (half_pos he),
    ht.eventually (gt_mem_nhds (half_pos he))] with i hi hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (conditional_nonneg _ _)]
  refine (conditional_comparison i χ ψ (ψ/β) (low χ α z) w hi).trans_lt ?_
  rw [add_right_comm _ (ε / 2)]
  exact lt_of_lt_of_eq (add_lt_add_left hu (ε/2)) (add_halves ε)

end Joint

theorem Cube.Structure.joint_conditional (hs : Cube.Structure) (χ : D →* Circle)
    {ψ : D →* Circle} (hn : ¬LocalCharacter ψ) :
    Tendsto (fun i => Joint.conditional i (Joint.test χ ψ)) five (𝓝 0) := by
  by_cases h : ¬Pretends χ ∨ ¬Pretends ψ
  · exact Joint.aperiodic_conditional hs h
  push Not at h
  exact Joint.pretentious_conditional h.1 h.2 hn

theorem Cube.Structure.joint_nonlocal (hs : Cube.Structure) (χ : D →* Circle)
    {ψ : D →* Circle} (hn : ¬LocalCharacter ψ) :
    Tendsto (fun i => (weights i).complex (Joint.test χ ψ)) five (𝓝 0) :=
  squeeze_zero_norm (fun i => Joint.coarse_bound i _) (hs.joint_conditional χ hn)

end Pythagorean

