import Pythagorean.CodeDiagonal
import Pythagorean.CodeField
import Pythagorean.CodeFresh
import Pythagorean.CodeScalar

/-!
# Diagonal scalar tests on one state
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

variable (K : Kernel Y (Three X)) [IsMarkovKernel K] (a : Components.Order)

abbrev tests (y : Y) (j : ProbeIndex X) := field K a j y

theorem generator_mem (μ : Measure X) [IsProbabilityMeasure μ] (y : Y) (j : ProbeIndex X) :
    MemLp (tests K a y j) 2 μ := by
  have hm : Measurable (field K a j y) :=
    (field_meas K a j).comp (measurable_const.prodMk measurable_id)
  exact MemLp.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (field_bound K a j y))

def station (μ : Measure X) [IsProbabilityMeasure μ] (y : Y) (j : ProbeIndex X) :=
  (generator_mem K a μ y j).toLp (tests K a y j)

theorem station_ae (μ : Measure X) [IsProbabilityMeasure μ] (y : Y) (j : ProbeIndex X) :
    ⇑(station K a μ y j) =ᵐ[μ] tests K a y j := (generator_mem K a μ y j).coeFn_toLp

theorem vector_ae (μ : Measure X) [IsProbabilityMeasure μ] (c : Name) :
    ⇑(vector μ c) =ᵐ[μ] raw c := circ_apply (decode_single c)

theorem single_scalar {J : Y → Set ℕ} {F : Y → ℕ → Name}
    (he : ∀ᵐ y ∂ρ, Orthonormal ℂ (fun n : J y => vector μ (F y n)))
    (h : ∀ᵐ y ∂ρ, ∀ᵐ z ∂ρ, Scalar μ (J y) (fun n => raw (F y n)) (tests K a y) (tests K a z)) :
    ∀ᵐ y ∂ρ, Scalar μ (J y) (fun n => raw (F y n)) (tests K a y) (tests K a y) := by
  have hi (y z : Y) :
      Scalar μ (J y) (fun n => raw (F y n)) (tests K a y) (tests K a z) ↔
        ScalarTest (J y) (fun n => vector μ (F y n)) (station K a μ y) (station K a μ z) :=
    scalar_iff (fun n => vector_ae μ (F y n)) (station_ae K a μ y) (station_ae K a μ z) _
  have hd := scalar_diagonal (u := station K a μ) (e := fun y n => vector μ (F y n))
    he (h.mono fun y hy => hy.mono fun z hz => (hi y z).mp hz)
  exact hd.mono fun y hy => (hi y y).mpr hy

end Pythagorean.Codes

