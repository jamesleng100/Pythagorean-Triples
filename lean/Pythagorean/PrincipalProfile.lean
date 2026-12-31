import Pythagorean.PrincipalMultiplier
import Pythagorean.PrincipalComparison

/-!
# A local profile sufficient for uniform improvement

The first budget bounds the number of values of the local multiplier on
the ordinary interval. The second bounds the number of local conditions
needed on the polygon. Only the latter may depend on the starting atom.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Filter Set
open scoped Classical

structure Profile (L : Eight → Lattice) (N : ℕ) (T : Scheme) (k B C : ℕ)
    (δ η κ : ℝ) where
  residual : Interval N → T.LabelsAt k
  shift : Fin C → Eight → T.LabelsAt k
  joint : Fin C → Mass (Eight → T.LabelsAt k)
  few : FewRatios (fun n => T.project k (posNat n.val)) residual B (η/2)
  near : ∀ r, Near (joint r) (product (fun i n => shift r i * residual n)) κ
  combine : ∀ A : Set (Eight → T.LabelsAt k), ∀ u : ℝ, 0 ≤ u →
    (∀ r, joint r A ≤ u) → portion L N (T.labels k ⁻¹' A) ≤ 4*u + δ/4

def Profiles (S : Set Scheme) : Prop :=
  ∀ L : Eight → Lattice, Separate L → ∀ δ η κ : ℝ, 0 < δ → 0 < η → 0 < κ →
    ∃ B : ℕ, ∀ α : ℝ, 0 < α → ∃ C : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ T ∈ S, ∀ k, δ ≤ portion L N (T.pass k) → atoms N T k α →
        Nonempty (Profile L N T k B C δ η κ)

namespace Profile

variable {L : Eight → Lattice} {N k B C : ℕ} {T : Scheme} {δ η κ : ℝ}
    (P : Profile L N T k B C δ η κ)

def law (r : Fin C) := product (fun i n => P.shift r i * P.residual n)

theorem law_independent (hn : 0 < N) (r : Fin C) : Independent (P.law r) := by
  letI := interval_has hn
  exact product_independent _

theorem heavy_implies_atoms (hn : 0 < N) (he : 0 < η) (r : Fin C) (y : Eight → T.LabelsAt k)
    (h : allHeavy (P.law r) η ((T.descend k).prefixAt k) y) :
    atoms N T k ((η/2)/(B+1)) := by
  letI := interval_has hn
  intro i
  have hh := h i
  unfold Heavy law at hh
  rw [product_marginal] at hh
  exact transfer_atom P.few he i (P.shift r i) (y i) hh

end Profile

end Pythagorean.Principal

