import Pythagorean.ReverseExchange
import Pythagorean.SecondAtoms
import Pythagorean.PrimeEscape

/-!
# Removing a locally finite factor using a reverse prediction
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Filter Successive Labels Concentration Bohr

variable {P : Ultrafilter Five} {G : Type} [CommGroup G] {f : D → G} {η : D →* G}
  {E : Set Param}

theorem eventually_cutoff (d : ℕ) : ∀ᶠ i in five, d ≤ cutoff i := by
  apply eventually_curry_iff.mpr
  filter_upwards with l
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop d] with r hr
  filter_upwards with j
  obtain ⟨k,y,n⟩ := j
  change d ≤ r + 9 + k + y
  omega

theorem reverse_finite (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (hf : FiniteDefect f) (he : ¬ Rare weights P E)
    (hg : FiniteNear (fun q => f q / η q)) (hv : FinitePrimeValues η)
    (F : G → G) (hF : ∀ p ∈ E, f (legTwo p) = F (f (legOne p))) : FiniteNear f := by
  classical
  obtain ⟨B,hB,hb⟩ := hg.second
  obtain ⟨d,C,hC,hc⟩ := hg.draw_list (local_ratio_defect hf η)
  obtain ⟨H,hH,hs⟩ := hv
  let _ : Fintype B := hB.fintype
  let _ : Fintype C := hC.fintype
  let _ : Fintype H := Fintype.ofFinite _
  by_contra hn
  obtain ⟨ε,hε,hr⟩ := Recovery.not_rare_lower he
  apply hr
  let m := (Fintype.card (Choices B C H) : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  let δ := ε / (4 * (m+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : (m+1)*δ = ε/4 := by unfold δ; field_simp
  have hy : m*δ ≤ ε/4 := by linarith
  filter_upwards [uniform_second hp ha hf hn hδ,hb.filter_mono hp,
    (eventually_cutoff d).filter_mono hp,
    (sparse_weights hs (show 0 < ε/4 by positivity)).filter_mono hp] with i hi ht hd hu
  obtain ⟨l,r,k,y,n⟩ := i
  let s := levels r k y
  have hh := reverse_exchange (s := s) (B := B) (C := C) η H F hF
    (offset l) (l+1) (ordered l) n ht (hc s hd _ _ _) (ε := δ) (fun b => (hi b).le)
  change (weights (l,r,k,y,n)).mean (E.indicator fun _ => (1:ℝ)) ≤
    2 * (weights (l,r,k,y,n)).mean
      (fun a => flag (exceptional (outside η H) (cutoff (l,r,k,y,n)) a)) + m * δ at hh
  linarith

end Pythagorean.Local

