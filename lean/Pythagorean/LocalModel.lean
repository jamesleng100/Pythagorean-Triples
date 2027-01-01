import Pythagorean.LocalLaws
import Pythagorean.LocalPlane
import Pythagorean.LocalProducts

/-!
# The joint dependence left after stripping off a moving homomorphism

The residual term is the discrepancy of the complete periodic averages.
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter Sieve
open scoped Classical Topology

variable {Q R : ℕ} [NeZero R] {L : Eight → Lattice}
    {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {V : ∀ k, D →* G k}

def defect (L : Eight → Lattice) (w : Eight → ZMod R → ℂ) :=
  cmean (weightAt L w) - ∏ i, cmean (w i)

theorem model_product (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (hv : Moving P V) (W : ∀ k, ZMod R → G k) (ψ : ∀ k, Eight → G k →* Circle) :
    Tendsto (fun k => (∏ i, intLaw (N k) (model (V k) (W k)) (ψ k i)) -
      (∏ i, cmean (scalar (W k) (ψ k i))) *
        ∏ i, intervalMean (N k) ((ψ k i).comp (V k))) P (𝓝 0) := by
  simp_rw [← prod_mul_distrib]
  refine prod_limit univ (fun k i => ?_) (fun k i => ?_) fun i => ?_
  · have : Nonempty (Interval (N k)) := interval_has (hn k)
    exact mean_bound_one _
  · rw [norm_mul]
    exact mul_le_one₀ (mean_bound (norm_scalar _ _)) (norm_nonneg _) (int_bound (hn k) _)
  simp_rw [law_model]
  exact modulated_interval hn ht _ (hv.phase hn ht (fun k => ψ k i))
    (fun k => scalar (W k) (ψ k i)) (fun k => norm_scalar _ _)

theorem model_limit (hs : Structure) (hL : Separate L) (h : Q.Coprime R) (r : Plane Q)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop)
    (hv : Moving P V) (W : ∀ k, ZMod R → G k) (ψ : ∀ k, Eight → G k →* Circle) :
    Tendsto (fun k => diffLaw L r (N k) (model (V k) (W k)) (ψ k) -
      defect L (fun i => scalar (W k) (ψ k i)) *
        ((∏ i, intervalMean (N k) ((ψ k i).comp (V k))) * total L r (N k) 1))
      P (𝓝 0) := by
  have hx := modulated_plane hs hL h r hn ht (fun k i => (ψ k i).comp (V k))
    (fun i => hv.phase hn ht (fun k => ψ k i))
    (fun k => weightAt L (fun i => scalar (W k) (ψ k i))) (fun k => norm_weight L _ _)
  have hy := bounded_mul_zero (fun k => total_one_bound L r (N k)) (model_product hn ht hv W ψ)
  have hu := hx.sub hy
  rw [sub_zero] at hu
  refine hu.congr' (Eventually.of_forall fun k => ?_)
  simp only [diffLaw,corr_model,defect]
  ring

end Pythagorean.Residues

