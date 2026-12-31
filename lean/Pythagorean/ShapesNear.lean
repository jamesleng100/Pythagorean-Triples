import Pythagorean.GridSlopes

/-!
# The second ratio enters every prescribed cell uniformly on the support
-/

noncomputable section

namespace Pythagorean.Local

open Filter Sieve Successive Spectrum

theorem window_arch {d e : ℕ} {p : Param} (he : 0 < e)
    (h : Window d e p.second p.third) : |arch (legTwo p)| ≤ 1/(e:ℝ) := by
  have ht := real_pos (legTwo p)
  have hp : 0 < (p.third:ℝ) := by exact_mod_cast p.third_pos
  have hs : 0 < (p.second:ℝ) := by exact_mod_cast p.second_pos
  have hu : ((legTwo p).val:ℝ) ≤ 1 := by
    rw [real_second,div_le_one hp]
    exact_mod_cast (show p.second ≤ p.third by unfold Param.second Param.third; omega)
  have hb : ((legTwo p).val:ℝ)⁻¹ ≤ ((e:ℝ)+1)/e := by
    rw [real_second,inv_div,div_le_div_iff₀ hs (by positivity),mul_comm _ (e:ℝ)]
    exact_mod_cast h.2.2.2.2.2
  rw [arch,abs_of_nonpos (Real.log_nonpos ht.le hu),← Real.log_inv]
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  have he' : (e:ℝ) ≠ 0 := by positivity
  rw [add_div,div_self he'] at hb
  linarith

theorem local_on_support {A : Set D} (h : A ∈ near) :
    ∀ᶠ i in five, ∀ p ∈ (weights i).shapes, legTwo p ∈ A ∧ p.third ≤ 2*p.second := by
  obtain ⟨d,hd,δ,hδ,hA⟩ := h
  obtain ⟨e,he,hδ'⟩ := ((eventually_ge_atTop 1).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ))).exists
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop e] with l hl
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop d] with r hr
  filter_upwards with j
  obtain ⟨k,y,n⟩ := j
  intro p hp
  have hw := shapes_local hd hr hl k y n p hp
  have ht := shapes_local hd hr (he.trans hl) k y n p hp
  exact ⟨hA ⟨⟨p.second,p.third,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,rfl⟩,
    (window_arch he hw).trans_lt hδ'⟩,by simpa using ht.2.2.2.2.2⟩

end Pythagorean.Local

