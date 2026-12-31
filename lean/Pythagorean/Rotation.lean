import Pythagorean.ArithRelation
import Pythagorean.Gram

/-! # Translation tests in the first coordinate -/

noncomputable section

namespace Pythagorean

open Filter TopologicalSpace
open scoped Topology

variable {ι : Type}

def RotationTest (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {G : Type} [CommGroup G] [TopologicalSpace G] [MetrizableSpace G] [CompactSpace G]
    [IsTopologicalGroup G] (η : D →* G) (f : G × G → ℝ), Continuous f → ∀ q : D,
    Tendsto (fun i => (u i).mean fun p =>
      f (η (legOne p),η (legTwo p)) - f (η q * η (legOne p),η (legTwo p))) P (𝓝 0)

end Pythagorean
