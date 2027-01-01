import Pythagorean.LocalModel

/-!
# Uniform comparison for all characters with an explicit complete-residue error
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Pythagorean.Cube Filter Sieve
open scoped Classical Topology

variable {Q R : ℕ} [NeZero R] {L : Eight → Lattice}
    {ι : Type} {P : Ultrafilter ι} {N : ι → ℕ}
    {G : ι → Type} [∀ k, CommGroup (G k)] {V : ∀ k, D →* G k}
    {ε ρ : ℝ}

theorem norm_mass (L : Eight → Lattice) (r : Plane Q) (n : ℕ) :
    ‖total L r n 1‖ = mass L r n := by
  rw [total_one,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos _)]
  rfl

def Independent {A : Type} [CommGroup A] (L : Eight → Lattice) (W : ZMod R → A) (ρ : ℝ) :=
  ∀ ψ : Eight → A →* Circle, ‖defect L (fun i => scalar W (ψ i))‖ ≤ ρ

theorem model_compare [NeZero Q] (hs : Structure) (hL : Separate L) (h : Q.Coprime R)
    (hn : ∀ k, 0 < N k) (ht : Tendsto N P atTop) (hv : Moving P V)
    (W : ∀ k, ZMod R → G k) (hw : ∀ k, Independent L (W k) ρ) (he : 0 < ε) :
    ∀ᶠ k in (P : Filter ι), ∀ r : Plane Q, ∀ ψ : Eight → G k →* Circle,
      ‖diffLaw L r (N k) (model (V k) (W k)) ψ‖ ≤ ε + ρ * mass L r (N k) := by
  refine eventually_all.mpr fun r => ?_
  refine eventually_all_tests (X := fun k => Eight → G k →* Circle)
    (fun k ψ => ‖diffLaw L r (N k) (model (V k) (W k)) ψ‖ ≤ ε + ρ * mass L r (N k)) ?_
  intro ψ
  have hu := model_limit hs hL h r hn ht hv W ψ
  filter_upwards [Metric.tendsto_nhds.mp hu ε he] with k hk
  rw [dist_zero_right] at hk
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hk.le ?_)
  rw [norm_mul,norm_mul,← mul_assoc,← norm_mass]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
    (int_product_bound (hn k) _)).trans (hw k (ψ k))) (norm_nonneg _)

end Pythagorean.Residues

