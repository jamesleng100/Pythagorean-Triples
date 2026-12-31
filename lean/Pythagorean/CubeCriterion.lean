import Pythagorean.SignalProgression
import Pythagorean.CubeLines
import Pythagorean.FourierProfileCriterion

/-!
# A single cyclic structure hypothesis for both linear input estimates
-/

noncomputable section

namespace Pythagorean

open Filter Sieve Successive Labels Gaussian Principal

theorem partitionRegular_of_cyclic_structure {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (hs : Cube.Structure)
    (hu₁ : ∀ p : ℕ, ∀ [Fact p.Prime], FourierProfile p)
    (hu₂ : FourierProfile 1) (had : AdditiveLines)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_fourier_profiles hp (hs.linear Signal.residue_means)
    hs.line_detection hu₁ hu₂ had hr

end Pythagorean

