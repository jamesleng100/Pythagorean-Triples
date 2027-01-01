import Pythagorean.SatingPathLaw
import Pythagorean.SatingLayers

/-!
# The tower measure is unique and carries the diagonal action
-/

noncomputable section

namespace Pythagorean.Sating.Chain

open MeasureTheory Filter Set MeasurableSpace

variable (c : Chain)

abbrev levels (i : ℕ) := (c.A i).m.comap (c.atStage i)

def shift (q : D) (x : c.Path) : c.Path := fun i => (c.A i).T.T q (x i)

theorem shift_measurable (q : D) : Measurable (c.shift q) :=
  measurable_pi_lambda _ fun i => ((c.A i).T.preserves q).measurable.comp (c.atStage_measurable i)

variable {c} {μ ν : Measure c.Path}

theorem Valid.layers (h : c.Valid μ) (g : c.Valid ν) : Layers (μ+ν) c.levels := by
  refine ⟨fun i => (c.atStage_measurable i).comap_le,?_⟩
  rintro i _ ⟨B,hb,rfl⟩
  refine ⟨_,⟨_,(c.f i).mp.measurable hb,rfl⟩,Layers.add_iff.mpr ⟨?_,?_⟩⟩
  · filter_upwards [h.link i] with y hy
    exact congrArg (· ∈ B) hy
  filter_upwards [g.link i] with y hy
  exact congrArg (· ∈ B) hy

theorem Valid.unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : c.Valid μ) (g : c.Valid ν) : μ = ν := by
  refine (h.layers g).ext le_rfl ?_
  rintro i _ ⟨B,hb,rfl⟩
  exact ((h.mp i).measure_preimage hb.nullMeasurableSet).trans
    ((g.mp i).measure_preimage hb.nullMeasurableSet).symm

theorem Valid.shifted (h : c.Valid μ) (q : D) : c.Valid (μ.map (c.shift q)) := by
  refine ⟨fun i => ⟨c.atStage_measurable i,?_⟩,fun i => ?_⟩
  · rw [Measure.map_map (c.atStage_measurable i) (c.shift_measurable q)]
    exact (((c.A i).T.preserves q).comp (h.mp i)).map_eq
  change ∀ᵐ y ∂(μ.map (c.shift q)), c.atStage i y = ((c.f i).π ∘ c.atStage (i+1)) y
  rw [ae_map_iff (c.shift_measurable q).aemeasurable
    (measurableSet_eq_fun (c.atStage_measurable i)
      ((c.f i).mp.measurable.comp (c.atStage_measurable (i+1))))]
  filter_upwards [h.link i] with y hy
  exact (congrArg ((c.A i).T.T q) hy).trans ((c.f i).eqv q _).symm

def Valid.action [IsProbabilityMeasure μ] (h : c.Valid μ) : Action μ where
  T := c.shift
  one x := funext fun i => (c.A i).T.one _
  mul a b x := funext fun i => (c.A i).T.mul _ _ _
  preserves q := by
    haveI := Measure.isProbabilityMeasure_map (μ := μ) (c.shift_measurable q).aemeasurable
    exact ⟨c.shift_measurable q,(h.shifted q).unique h⟩

end Pythagorean.Sating.Chain

