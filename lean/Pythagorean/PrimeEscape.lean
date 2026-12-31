import Pythagorean.DrawExchange
import Pythagorean.MovingAtom
import Pythagorean.TailCriterion

/-!
# From the ordinary finite-value property to weighted escape
-/

noncomputable section

namespace Pythagorean.Sieve

open Concentration Bohr Set Successive Filter

variable {B : Set ℕ} {G : Type} [CommGroup G] {E : Set Param}
  {η : D →* G} {P : Ultrafilter Five}

theorem sparse_weights (h : Sparse B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in five, (weights i).mean (fun a => flag (exceptional B (cutoff i) a)) ≤ ε := by
  obtain ⟨b,hb⟩ := sparse_grid h he
  apply eventually_curry_iff.mpr
  filter_upwards with l
  apply eventually_curry_iff.mpr
  filter_upwards with r
  apply eventually_curry_iff.mpr
  filter_upwards with k
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop b] with y hy
  let s := levels r k y
  have hs : b ≤ s.Y := by unfold s levels; dsimp only; omega
  let g := fun z : Angle l × s.Draw => s.grid z.2 (offset l z.1) (l+1) (ordered l z.1)
  filter_upwards [eventually_all.mpr (fun i => hb s.Y hs (g i) rfl)] with n hn
  change (Grid.mixture g n).mean (fun a => flag (exceptional B s.Y a)) ≤ ε
  rw [mixture_mean]
  exact avg_le hn

theorem escape_prime_values (hp : (P : Filter Five) ≤ five)
    (ht : CompactTest weights P legOne) (hf : FinitePrimeValues η)
    (hi : (range η).Infinite) (hd : Determines η E) : Rare weights P E := by
  classical
  obtain ⟨H,hH,hs⟩ := hf
  let _ : Fintype H := Fintype.ofFinite _
  by_contra he
  obtain ⟨ε,hε,hn⟩ := Recovery.not_rare_lower he
  apply hn
  let δ := ε / (4 * (Fintype.card (H × H):ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : (Fintype.card (H × H):ℝ) * δ = ε/4 := by
    unfold δ
    field_simp
  filter_upwards [ht.uniform_atoms η hi hδ,
    (sparse_weights hs (show 0 < ε/4 by positivity)).filter_mono hp] with i ha hb
  obtain ⟨l,r,k,y,n⟩ := i
  let s := levels r k y
  have hh := s.exchange_bound (offset l) (l+1) (ordered l) η H hd n
    (ε := δ) (fun b => (ha b).le)
  change (weights (l,r,k,y,n)).mean (E.indicator fun _ => (1:ℝ)) ≤
    2 * (weights (l,r,k,y,n)).mean
      (fun a => flag (exceptional (outside η H) (cutoff (l,r,k,y,n)) a)) +
      Fintype.card (H × H) * δ at hh
  rw [hc] at hh
  linarith

end Pythagorean.Sieve

