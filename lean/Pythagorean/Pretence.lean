import Pythagorean.LocalRemoval
import Pythagorean.WeightCriterion

/-!
# The two number-theoretic estimates in the second-ratio argument

The aperiodic input is needed only for one non-split quadratic and
two linear forms. The concentration input concerns the prime factors
above the last cutoff, after removal of a comparison character.
-/

noncomputable section

namespace Pythagorean

open Filter Successive Spectrum Labels
open scoped Topology

namespace Sieve

def SmallDiscrepancy (δ : D →* Circle) : Prop :=
  Summable (fun p : Nat.Primes => ‖(δ (posNat p.val):ℂ) - 1‖^2 / (p.val:ℝ))

def Pretends (χ : D →* Circle) : Prop :=
  ∃ ψ : D →* Circle, LocalCharacter ψ ∧ SmallDiscrepancy (χ / ψ)

def TailEstimate : Prop := ∀ δ : D →* Circle, SmallDiscrepancy δ → Concentrates δ

def AperiodicEstimate : Prop :=
  ∀ χ : D →* Circle, ¬Pretends χ →
    Tendsto (fun i => (weights i).complex fun a => (χ (legTwo a):ℂ)) five (𝓝 0)

theorem cancellation_of_inputs (ht : TailEstimate) (ha : AperiodicEstimate) : Cancellation := by
  intro ω hn
  by_cases h : Pretends (phase ω)
  · obtain ⟨ψ,hl,hψ⟩ := h
    exact nonlocal_cancel hn hl (ht _ hψ)
  · exact ha _ h

end Sieve

open Sieve

theorem partitionRegular_of_scalar_inputs {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ht : TailEstimate) (ha : AperiodicEstimate)
    (h₁ : PrimeFieldProblem weights P) (h₂ : RationalFieldProblem weights P)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_box_weights hp (cancellation_of_inputs ht ha) h₁ h₂ hr

end Pythagorean
