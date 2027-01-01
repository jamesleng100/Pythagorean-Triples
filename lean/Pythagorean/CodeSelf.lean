import Pythagorean.CodeCheck

/-!
# Specializing all the tests of a draw to its common marginal law
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}

open Components ProbabilityTheory

variable [Nonempty X] {Y : Type} [MeasurableSpace Y] {ρ : Measure Y} [IsProbabilityMeasure ρ]

theorem self_of_pair (K : Kernel Y (Three X)) [IsMarkovKernel K]
    {d : Y → Position → Measure X} [∀ y i, IsProbabilityMeasure (d y i)]
    (a : Components.Order) (F : ℕ → Y → Tuple)
    (hp : ∀ᵐ y ∂ρ, Pairs (K y) (d y)) (hs : ∀ᵐ y ∂ρ, d y a.i = μ)
    (h : ∀ᵐ y ∂ρ, ∀ᵐ z ∂ρ, check (K y) (d y) a (fun n => F n y) (tests K a y) (tests K a z)) :
    ∀ᵐ y ∂ρ, check (K y) (d y) a (fun n => F n y) (tests K a y) (tests K a y) := by
  let J (y : Y) := fresh (K y) (d y) a (fun n => F n y)
  let G (y : Y) (n : ℕ) := (F n y).1
  have he : ∀ᵐ y ∂ρ, Orthonormal ℂ (fun n : J y => vector μ (G y n)) := by
    filter_upwards [hp,hs] with y hy hy'
    subst μ
    exact fresh_orthonormal hy a (fun n => F n y)
  have h₂ : ∀ᵐ y ∂ρ, ∀ᵐ z ∂ρ,
      Scalar μ (J y) (fun n => raw (G y n)) (tests K a y) (tests K a z) := by
    filter_upwards [h,hs] with y hy hy'
    rw [← hy']
    exact hy
  have hh := single_scalar K a (J := J) (F := G) he h₂
  filter_upwards [hh,hs] with y hy hy'
  rw [← hy'] at hy
  exact hy

end Pythagorean.Codes

