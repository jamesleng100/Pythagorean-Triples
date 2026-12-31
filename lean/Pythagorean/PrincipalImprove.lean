import Pythagorean.PrincipalSelection

/-!
# A profile with a uniform multiplier budget gives uniform improvement
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Filter

theorem improvement {S : Set Scheme} (h : Profiles S) : Improvement S := by
  intro L hL δ hd
  let η := min 1 (δ/256)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨κ,hκ,hcmp⟩ := Tree.light_comparison Eight he (min_le_left _ _)
    (by positivity : 0 < δ/32)
  obtain ⟨B,hB⟩ := h L hL δ η κ hd he hκ
  let c := min 1 (η/2/(B+1))
  refine ⟨c,by unfold c; positivity,min_le_left _ _,?_⟩
  intro α ha
  obtain ⟨C,hC⟩ := hB α ha
  refine ⟨Profile.threshold δ η C,by unfold Profile.threshold; positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hC] with N hn hN
  intro T ht k E hs hp hw
  obtain ⟨P⟩ := hN T ht k (hp.trans (portion_mono L N hs)) hw
  have hl (r) : P.joint r ((T.descend k).lightSuccess (P.law r) η k) ≤ δ/16 := by
    refine (hcmp (T.descend k) (P.joint r) _ (P.law_independent hn r) (P.near r) k).trans ?_
    have hh : (Fintype.card Eight : ℝ) = 8 := by norm_num [Eight,Four]
    rw [hh]
    linarith only [show η ≤ δ/256 from min_le_right _ _]
  obtain ⟨h₁,h₂⟩ := P.select_part hn hd he (P.heavy_mass hd hs hp hl)
  exact ⟨atoms_mono h₁ (min_le_right _ _),h₂⟩

end Pythagorean.Principal

