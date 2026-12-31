import Pythagorean.CompactTest
import Pythagorean.ProjectiveExclusion

/-!
# The second ratio and finite-order tests

It suffices that in each prime order only countably many maps to
the cyclic group fail to have a uniform second-ratio distribution.
-/

noncomputable section

namespace Pythagorean.Recovery

open Filter Set
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

abbrev Cyclic (p : ℕ) := Multiplicative (ZMod p)

def UniformValue {G : Type} [Monoid G] [Fintype G] (u : ι → Weights) (P : Ultrafilter ι)
    (η : D →* G) : Prop :=
  ∀ a : G, Tendsto (fun i => (u i).mean ({p | η (legTwo p) = a}.indicator fun _ => (1:ℝ)))
    P (𝓝 (1/(Fintype.card G:ℝ)))

def RigidSecond (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ [NeZero p],
    {η : D →* Cyclic p | ¬ UniformValue u P η}.Countable

def SecondDiffuse (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ {G : Type} [CommGroup G] [Infinite G] (η : D →* G), Function.Surjective η →
    BoundedExponent G → ∀ a, Rare u P {p | η (legTwo p) = a}

theorem SecondDiffuse.quotients (h : SecondDiffuse u P) (hr : RotationTest u P)
    (hh : ∀ {G : Type} [CommGroup G] [Infinite G] (η : D →* G), Function.Surjective η →
      ∀ r, CompactTest u P r → ∀ a, Rare u P {p | η (r p) = a}) : DiffuseQuotients u P := by
  intro G _ _ η hη hg
  exact ⟨hh η hη _ hr.first,h η hη hg,hh η hη _ hr.ratio⟩

end Pythagorean.Recovery
