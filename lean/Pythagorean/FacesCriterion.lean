import Pythagorean.FormsCriterion
import Pythagorean.FieldFaces

/-!
# The conditional implication with a face-field input in characteristic p
-/

noncomputable section

namespace Pythagorean

open Sieve Filter Successive Labels Gaussian Commuting PrimeScale

namespace Gaussian

def DiffusePrincipal (K : Type) [Field K] : Prop :=
  ∀ {R M : Type} [CommRing R] [Algebra K R] [AddCommGroup M] [Module R M]
    (η : D →* Rˣ), (∀ q, IsNilpotent ((η q:R)-1)) →
    ∀ (L : Eight → Lattice), Separate L → ∀ (c : Four → Rˣ) (v : Four → M),
    (∀ i, Faithful R (v i)) → Diffuse η →
    vanishes (fun N z => Inside L N z ∧ equation η L c v z)

theorem principal_of_diffuse {K : Type} [Field K] (h : DiffusePrincipal K) :
    PrincipalLines K := by
  intro R M _ _ _ _ η hn L hl c v hv hf
  exact h η hn L hl c v hv (diffuse_of_not_finite hf)

end Gaussian

theorem partitionRegular_of_faces {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : LinearCancellation)
    (hl : ∀ p : ℕ, ∀ [Fact p.Prime], Faces.FieldInput p)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], DiffusePrincipal (ZMod p))
    (hu₂ : DiffusePrincipal ℚ) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_forms hp ha (fun p _ => Faces.field_lines (hl p))
    (fun p _ => principal_of_diffuse (K := ZMod p) (hu₁ p))
    (principal_of_diffuse (K := ℚ) hu₂) had hr

end Pythagorean

