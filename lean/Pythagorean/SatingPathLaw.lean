import Pythagorean.SatingPaths

/-!
# Existence of a probability measure on the countable tower
-/

noncomputable section

namespace Pythagorean.Sating.Chain

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

variable (c : Chain)

def atStage (i : ℕ) (y : c.Path) := y i

theorem atStage_measurable (i : ℕ) : Measurable (c.atStage i) :=
  measurable_pi_apply i

structure Valid (ν : Measure c.Path) : Prop where
  mp : ∀ i, MeasurePreserving (c.atStage i) ν (c.A i).μ
  link : ∀ i, c.atStage i =ᵐ[ν] (c.f i).π ∘ c.atStage (i+1)

theorem exists_edges : ∃ ν : ProbabilityMeasure c.Path, ∀ i,
    MeasurePreserving (c.edge i) (ν : Measure c.Path) (c.target i) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν,_,hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map c.approx) (by simp)
  have h : Tendsto c.approx U (𝓝 ν) := hν
  refine ⟨ν,fun i => ?_⟩
  have h₁ := ((ProbabilityMeasure.continuous_map (c.edge_continuous i)).tendsto ν).comp h
  have h₂ : Tendsto (fun n => (c.approx n).map (c.edge_continuous i).measurable.aemeasurable)
      U (𝓝 (c.target i)) := by
    refine (tendsto_const_nhds (x := c.target i)).congr' ?_
    have ht : ∀ᶠ n in (U : Filter ℕ), i+1 ≤ n :=
      (eventually_ge_atTop (i+1)).filter_mono (Ultrafilter.of_le _)
    exact ht.mono fun n hn => (c.edge_law hn).symm
  exact ⟨(c.edge_continuous i).measurable,
    congrArg (fun R : ProbabilityMeasure ((c.A i).X × (c.A (i+1)).X) => (R : Measure ((c.A i).X × (c.A (i+1)).X))) (tendsto_nhds_unique h₁ h₂)⟩

theorem exists_law : ∃ ν : ProbabilityMeasure c.Path, c.Valid (ν : Measure _) := by
  obtain ⟨ν,hν⟩ := c.exists_edges
  refine ⟨ν,⟨?_,?_⟩⟩
  · intro i
    refine ⟨c.atStage_measurable i,?_⟩
    change (ν : Measure _).map (Prod.fst ∘ c.edge i) = _
    rw [← Measure.map_map measurable_fst (hν i).measurable,(hν i).map_eq]
    change ((c.A (i+1)).μ.map (c.graph i)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (c.graph_measurable i)]
    exact (c.f i).mp.map_eq
  intro i
  have he : ∀ᵐ t ∂(c.target i : Measure ((c.A i).X × (c.A (i+1)).X)), t.1 = (c.f i).π t.2 := by
    change ∀ᵐ t ∂((c.A (i+1)).μ.map (c.graph i)), t.1 = ((c.f i).π ∘ Prod.snd) t
    rw [ae_map_iff (c.graph_measurable i).aemeasurable
      (measurableSet_eq_fun measurable_fst ((c.f i).mp.measurable.comp measurable_snd))]
    exact Eventually.of_forall fun _ => rfl
  exact (hν i).quasiMeasurePreserving.ae he

end Pythagorean.Sating.Chain

