import Pythagorean.RealizedEvent
import Pythagorean.OrbitFromRow
import Pythagorean.TailCriterion

/-!
# From scalar, principal-unit and additive estimates to the commuting inputs
-/

noncomputable section

namespace Pythagorean

open Labels Set Infinitesimal Sieve Successive Filter

namespace Commuting

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

theorem prime_field (ht : RotationTest u P)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], ScalarProblem (1 : D →* (ZMod p)ˣ) u P)
    (hp : ∀ p : ℕ, ∀ [Fact p.Prime], PrincipalProblem (ZMod p) u P) :
    PrimeFieldProblem u P := by
  intro A _ _ p hf hk F hc x z t hz
  by_contra h
  let _ : Fact p.Prime := ⟨hf⟩
  let _ : Module (ZMod p) A := AddCommGroup.zmodModule hk
  obtain ⟨R,_,_,M,_,_,g,e,hd,hg⟩ := realize (K := ZMod p) hc (fun a => ZMod.map_smul a)
  obtain ⟨I,hi,he⟩ := hg.evidence hc (x := x) (t := t) h hz
  have hw := (he.normalized_residues hi ht h hd (hg.escapes hc) (hs p) (hp p)).1
  obtain ⟨q,r,_,hne⟩ := choose_distinct (fun _ => ()) (Set.toFinite _)
  exact hne (hw.separate (show (1 : D →* (ZMod p)ˣ) q = (1 : D →* (ZMod p)ˣ) r from rfl))

theorem rational_field (ht : RotationTest u P)
    (hs : ScalarProblem square u P) (hp : PrincipalProblem ℚ u P)
    (tr : RespectsTriangles u P) (had : AdditiveEstimate) :
    RationalFieldProblem u P := by
  intro V _ _ _ F hc x z t hz h
  obtain ⟨R,_,_,M,_,_,g,e,hd,hg⟩ := realize (K := ℚ) hc (fun a => map_rat_smul a)
  obtain ⟨I,hi,he⟩ := hg.evidence hc (x := x) (t := t) h hz
  exact hg.finite_normalized (he.finite_orbit hi ht h hd (hg.escapes hc) hs hp tr had)

end Commuting

open Commuting

theorem partitionRegular_of_arithmetic {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : FixedGridCancellation)
    (hs₁ : ∀ p : ℕ, ∀ [Fact p.Prime], ScalarProblem (1 : D →* (ZMod p)ˣ) weights P)
    (hs₂ : ScalarProblem square weights P)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], PrincipalProblem (ZMod p) weights P)
    (hu₂ : PrincipalProblem ℚ weights P) (had : AdditiveEstimate)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_grid_cancellation hp ha (prime_field hr.rotation hs₁ hu₁)
    (rational_field hr.rotation hs₂ hu₂ (transfer.mono hp) had) hr

end Pythagorean

