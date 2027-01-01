import Pythagorean.ProfileVanish

/-!
# A moving hypothesis after restricting to a tuple of character tests

The product of eight circles collects precisely the characters in this
test. It suffices that the projection to this product is moving.
-/

noncomputable section

namespace Pythagorean.Profiles

open Gaussian Principal Residues Pythagorean.Cube Finset Filter
open scoped Classical Topology

variable {L : Eight → Lattice} {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {V : ∀ k, D →* G k}
    {ψ : ∀ k, Eight → G k →* Circle}
    {Q R : ℕ} [NeZero R] {ρ ε : ℝ}

def bundle {A : Type} [CommGroup A] (χ : Eight → A →* Circle) : A →* (Eight → Circle) where
  toFun x i := χ i x
  map_one' := funext fun i => map_one (χ i)
  map_mul' x y := funext fun i => map_mul (χ i) _ _

def coordinate (i : Eight) : (Eight → Circle) →* Circle where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem bundle_moving (hv : ∀ i, Moving P (fun k => (ψ k i).comp (V k))) :
    Moving P (fun k => (bundle (ψ k)).comp (V k)) := by
  intro p hp
  filter_upwards [eventually_all.mpr fun i => hv i p hp] with k hk
  exact funext hk

theorem tested_limit (hs : Structure) (hL : Separate L) (h : Q.Coprime R) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (hv : ∀ i, Moving P (fun k => (ψ k i).comp (V k))) (W : ∀ k, ZMod R → G k) :
    Tendsto (fun k => diffLaw L r (N k) (model (V k) (W k)) (ψ k) -
      defect L (fun i => scalar (W k) (ψ k i)) *
        ((∏ i, intervalMean (N k) ((ψ k i).comp (V k))) * Pythagorean.Cube.total L r (N k) 1))
      P (𝓝 0) := by
  have hu := model_limit hs hL h r hn ht (bundle_moving hv)
    (fun k x => bundle (ψ k) (W k x)) (fun _ => coordinate)
  simp only [diffLaw,corr_model,law_model] at hu ⊢
  exact hu

theorem tested_compare (hs : Structure) (hL : Separate L) (h : Q.Coprime R) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (hv : ∀ i, Moving P (fun k => (ψ k i).comp (V k))) (W : ∀ k, ZMod R → G k)
    (hw : ∀ᶠ k in (P : Filter ι), ‖defect L (fun i => scalar (W k) (ψ k i))‖ ≤ ρ)
    (he : 0 < ε) :
    ∀ᶠ k in (P : Filter ι),
      ‖diffLaw L r (N k) (model (V k) (W k)) (ψ k)‖ ≤ ε + ρ * mass L r (N k) := by
  have hu := tested_limit hs hL h r hn ht hv W
  filter_upwards [Metric.tendsto_nhds.mp hu ε he,hw] with k hk hl
  rw [dist_zero_right] at hk
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hk.le ?_)
  rw [norm_mul,norm_mul,← mul_assoc,← norm_mass]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
    (int_product_bound (hn k) _)).trans hl) (norm_nonneg _)

end Pythagorean.Profiles

