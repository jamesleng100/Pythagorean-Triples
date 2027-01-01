import Pythagorean.ProfileCancel
import Pythagorean.BohrReturn

/-!
# If one tested restriction is unpredictable, both laws have vanishing coefficients
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Pythagorean.Cube Finset Filter Sieve Concentration
open scoped Classical Topology

variable {L : Eight → Lattice} {F : Type} [CommGroup F] [Finite F] {A : D →* F}
    {Q : ℕ} [NeZero Q] {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {U : ∀ k, D →* G k}
    {f : ∀ k, F →* G k} {ψ : ∀ k, Eight → G k →* Circle} {ξ : Eight → F →* Circle}
    {B : Set ℕ}

def Fixed (P : Ultrafilter ι) (U : ∀ k, D →* G k) (f : ∀ k, F →* G k)
    (A : D →* F) (B : Set ℕ) :=
  ∀ p : ℕ, p.Prime → p ∉ B → ∀ᶠ k in (P : Filter ι), U k (posNat p) = f k (A (posNat p))

def Restricts (P : Ultrafilter ι) (f : ∀ k, F →* G k)
    (ψ : ∀ k, Eight → G k →* Circle) (ξ : Eight → F →* Circle) :=
  ∀ᶠ k in (P : Filter ι), ∀ i, (ψ k i).comp (f k) = ξ i

theorem fixed_test (P : Ultrafilter ι) (f : ∀ k, F →* G k)
    (ψ : ∀ k, Eight → G k →* Circle) : ∃ ξ, Restricts P f ψ ξ := by
  letI := Fintype.ofFinite F
  have : Finite (F →* Circle) := Spectrum.finite_dual _
  obtain ⟨ξ,hξ⟩ := Bohr.constant_eventually P (fun k i => (ψ k i).comp (f k))
    (Set.finite_univ.subset (Set.subset_univ _))
  exact ⟨ξ,hξ.mono fun k hk i => congrFun hk i⟩

theorem coherent_test (hn : ∀ k, 0 < N k) (hg : Tendsto N P atTop)
    (hb : Sparse B) (hu : Fixed P U f A B) (hψ : Restricts P f ψ ξ) (i : Eight) :
    Signal.Coherent (planeData P N hn hg (fun k => (ψ k i).comp (U k))) ((ξ i).comp A) := by
  refine ⟨B,hb,fun p hp h => ?_⟩
  change Tendsto (fun k => (ψ k i (U k (posNat p)):ℂ)) P (𝓝 (ξ i (A (posNat p)):ℂ))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hu p hp h,hψ] with k hk hv
  rw [hk,← hv i,MonoidHom.comp_apply]

theorem unpredictable (hs : Structure) (hL : Separate L) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (hg : Tendsto N P atTop)
    (hb : Sparse B) (hu : Fixed P U f A B) (hψ : Restricts P f ψ ξ)
    (i : Eight) (hi : ¬ Predictable A (ξ i)) (S : ∀ k, ZMod Q → G k) :
    Tendsto (fun k => diffLaw L r (N k) (quotient (U k) (S k)) (ψ k)) P (𝓝 0) := by
  have hf := cancel_flat (coherent_test hn hg hb hu hψ i) hi
  have hc := flat_cell hs hL r hn hg (fun k j => (ψ k j).comp (U k)) i hf
  have hc' : Tendsto (fun k => corrLaw L r (N k) (quotient (U k) (S k)) (ψ k)) P (𝓝 0) :=
    squeeze_zero_norm (fun k => (quotient_bound L r (N k) (U k) (S k) (ψ k)).le)
      (by simpa only [norm_zero] using hc.norm)
  let v := fun k j => intLaw (N k) (quotient (U k) (S k)) (ψ k j)
  have hm : Tendsto (fun k => v k i) P (𝓝 0) := by
    simp only [v,quotient_law]
    exact flat_interval hn hg hf _ (fun _ _ => (Circle.norm_coe _).le)
  have hl (k j) : ‖v k j‖ ≤ 1 := by
    have : Nonempty (Interval (N k)) := interval_has (hn k)
    exact mean_bound_one _
  have hp := bounded_mul_zero (fun k => prod_unit (univ.erase i) (hl k)) hm
  have hx := hc'.sub (bounded_mul_zero (fun k => total_one_bound L r (N k)) hp)
  rw [sub_zero] at hx
  refine hx.congr' (Eventually.of_forall fun k => ?_)
  change _ = _ - (∏ j, v k j) * Pythagorean.Cube.total L r (N k) 1
  rw [← mul_prod_erase _ (v k) (mem_univ i)]
  ring

end Pythagorean.Profiles

