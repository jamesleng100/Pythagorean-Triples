import Pythagorean.DriftEndpoint

/-!
# A finite exceptional set on any compact subinterval of the common sector

The only identity is the one with no logarithmic drift and with all
four offsets equal. Its width vanishes everywhere.
-/

noncomputable section

namespace Pythagorean.Drift

open Gaussian Infinitesimal Set Filter
open scoped Topology

variable {p q : ℕ} {t : Turn p} {u : Turn q} {β a b c d : ℝ} {K : Set ℝ}

theorem identity_right (hl : lower u < lower t)
    (hk : IsCompact K)
    (hs : ∀ r ∈ K, r ∈ Ioo (lower t) (upper t) ∧ r ∈ Ioo (lower u) (upper u))
    (hi : {r | r ∈ K ∧ angular t β a b r = angular u β c d r}.Infinite) :
    β = 0 ∧ rowSize a b c d = 0 := by
  obtain ⟨r,hr,h⟩ := hi.exists_accPt_of_subset_isCompact hk (fun _ h => h.1)
  let J := Ioo (lower t) (min (upper t) (upper u))
  have hr' : r ∈ J := ⟨(hs _ hr).1.1,lt_min (hs _ hr).1.2 (hs _ hr).2.2⟩
  let F := fun x => angular t β a b x - angular u β c d x
  have hf : AnalyticOnNhd ℝ F J := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx.2
    exact (angular_analytic t β a b ⟨hx.1,h₁⟩).sub (angular_analytic u β c d ⟨hl.trans hx.1,h₂⟩)
  have he : EqOn F 0 J := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Ioo hr' ((accPt_iff_frequently_nhdsNE.mp h).mono
      (fun _ h => sub_eq_zero.mpr h.2))
  refine angular_rigidity ⟨hl,hr'.1.trans (hs _ hr).2.2⟩ (hr'.1.trans (hs _ hr).1.2) ?_
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr'.1.trans hr'.2))] with x hx hₓ
  exact sub_eq_zero.mp (he (show x ∈ J from ⟨hx,hₓ⟩))

theorem finite_rays (hne : p ≠ q) (hk : IsCompact K)
    (hs : ∀ r ∈ K, r ∈ Ioo (lower t) (upper t) ∧ r ∈ Ioo (lower u) (upper u))
    (hn : ¬ (β = 0 ∧ rowSize a b c d = 0)) :
    {r | r ∈ K ∧ angular t β a b r = angular u β c d r}.Finite := by
  by_contra hi
  apply hn
  rcases lt_or_gt_of_ne (lower_ne u t hne.symm) with hl|hl
  · exact identity_right hl hk hs hi
  have hh : {r | r ∈ K ∧ angular u β c d r = angular t β a b r}.Infinite :=
    Set.Infinite.mono (fun _ h => ⟨h.1,h.2.symm⟩) hi
  obtain ⟨h₁,h₂⟩ := identity_right hl hk (fun r hr => (hs r hr).symm) hh
  exact ⟨h₁,by rw [rowSize,add_comm |a-b|,abs_sub_comm b d]; exact h₂⟩

end Pythagorean.Drift

