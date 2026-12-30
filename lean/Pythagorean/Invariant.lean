import Mathlib

/-!
# A common invariant probability measure

A commuting family of continuous self-maps of a nonempty compact metrizable
space preserves a common Borel probability measure. For a finite subfamily,
average an already invariant measure under the next generator. Its cluster
points remain invariant under the previous generators. Compactness then
handles all the generators simultaneously.
-/

noncomputable section

namespace Pythagorean.Invariant

open MeasureTheory Filter Set Function
open scoped ENNReal Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X]

/-- The average always contains at least one term. -/
def average (u : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((↑(n+1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n+1), (u i : Measure X)), by
    constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

variable [TopologicalSpace X] [BorelSpace X]

def push {f : X → X} (hf : Continuous f) (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  μ.map hf.measurable.aemeasurable

theorem push_commute {f g : X → X} (hf : Continuous f) (hg : Continuous g)
    (h : Function.Commute f g) : Function.Commute (push hf) (push hg) := by
  intro μ
  apply ProbabilityMeasure.toMeasure_injective
  simp only [push, ProbabilityMeasure.toMeasure_map, Measure.map_map hf.measurable hg.measurable,
    Measure.map_map hg.measurable hf.measurable]
  rw [show f ∘ g = g ∘ f from funext h]

theorem push_average {f : X → X} (hf : Continuous f) (u : ℕ → ProbabilityMeasure X)
    (hu : ∀ k, push hf (u k) = u k) (n : ℕ) : push hf (average u n) = average u n := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [push, ProbabilityMeasure.toMeasure_map, Measure.map_apply hf.measurable hs]
  change (_ • ∑ i ∈ Finset.range (n+1), (u i : Measure X) : Measure X) (f ⁻¹' s) =
    (_ • ∑ i ∈ Finset.range (n+1), (u i : Measure X) : Measure X) s
  rw [Measure.smul_apply, Measure.smul_apply, Measure.finsetSum_apply, Measure.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Measure.map_apply hf.measurable hs]
  exact congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X) s) (hu k)

def test (g : X →ᵇ ℝ) (μ : ProbabilityMeasure X) : ℝ := ∫ x, g x ∂μ

theorem test_average (g : X →ᵇ ℝ) (F : ProbabilityMeasure X → ProbabilityMeasure X)
    (μ : ProbabilityMeasure X) (n : ℕ) :
    test g (average (fun k => F^[k] μ) n) = birkhoffAverage ℝ F (test g) (n+1) μ := by
  unfold test average birkhoffAverage birkhoffSum
  change (∫ x, g x ∂(((↑(n+1) : ℝ≥0∞)⁻¹) •
    ∑ i ∈ Finset.range (n+1), (F^[i] μ : Measure X))) = _
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro i _
    exact BoundedContinuousFunction.integrable _ g

theorem test_push {f : X → X} (hf : Continuous f) (g : X →ᵇ ℝ) (μ : ProbabilityMeasure X) :
    test g (push hf μ) = test (g.compContinuous ⟨f, hf⟩) μ := by
  unfold test push
  rw [ProbabilityMeasure.toMeasure_map, integral_map hf.aemeasurable
    g.continuous.aestronglyMeasurable]
  rfl

variable [T2Space X] [CompactSpace X]

/-- The discrepancy at the two ends of the average tends to zero. -/
theorem drift {f : X → X} (hf : Continuous f) (μ : ProbabilityMeasure X)
    (g : X →ᵇ ℝ) :
    let a := average (fun k => (push hf)^[k] μ)
    Tendsto (fun n => test g (push hf (a n)) - test g (a n)) atTop (𝓝 0) := by
  let F := push hf
  have hc : Continuous (test g) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ
      (isCompact_range hc).isBounded F μ)
  have heq (n : ℕ) : test g (push hf (average (fun k => F^[k] μ) n)) =
      birkhoffAverage ℝ F (test g) (n+1) (F μ) := by
    rw [test_push, test_average]
    unfold birkhoffAverage birkhoffSum
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← test_push]
    change test g (F (F^[k] μ)) = test g (F^[k] (F μ))
    rw [← iterate_succ_apply' F k μ, iterate_succ_apply]
  change Tendsto (fun n => test g (push hf (average (fun k => F^[k] μ) n)) -
    test g (average (fun k => F^[k] μ) n)) atTop (𝓝 0)
  simp only [heq, test_average]
  exact h

variable [HasOuterApproxClosed X]

/-- A weak cluster point of the averages is invariant. -/
theorem invariant_cluster {f : X → X} (hf : Continuous f) (μ ν : ProbabilityMeasure X)
    (h : MapClusterPt ν atTop (average (fun k => (push hf)^[k] μ))) :
    push hf ν = ν := by
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp h
  have hp : Continuous (push hf) := ProbabilityMeasure.continuous_map hf
  apply tendsto_nhds_unique ((hp.tendsto ν).comp ht)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have htg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g
  simpa [test, Function.comp_def] using ((drift hf μ g).mono_left hU).add htg


/-- Simultaneous Krylov–Bogolyubov theorem for commuting generators. -/
theorem exists_common_invariant {ι : Type*} [Nonempty X] (T : ι → X → X)
    (hc : ∀ i, Continuous (T i)) (hcomm : ∀ i j, Function.Commute (T i) (T j)) :
    ∃ μ : ProbabilityMeasure X, ∀ i, MeasurePreserving (T i) (μ : Measure X) μ := by
  classical
  let F := fun i => push (hc i)
  let K := fun i => {μ : ProbabilityMeasure X | F i μ = μ}
  have hk (i : ι) : IsClosed (K i) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (hc i)) continuous_id
  have hK : (⋂ i, K i).Nonempty := by
    apply CompactSpace.iInter_nonempty hk
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩, ?_⟩
      exact mem_iInter₂.mpr fun j hj => absurd hj (Finset.notMem_empty j)
    | @insert i s hi ih =>
      obtain ⟨μ, hμ⟩ := ih
      let u : ℕ → ProbabilityMeasure X := fun k => (F i)^[k] μ
      have hu (j : ι) (hj : j ∈ s) (k : ℕ) : F j (u k) = u k := by
        have e : F j μ = μ := mem_iInter₂.mp hμ j hj
        have comm : Function.Commute (F j) (F i) := push_commute _ _ (hcomm j i)
        exact (comm.iterate_right k μ).trans (congrArg ((F i)^[k]) e)
      have ha (n : ℕ) : average u n ∈ ⋂ j ∈ s, K j :=
        mem_iInter₂.mpr fun j hj => push_average (hc j) u (hu j hj) n
      have hclosed : IsClosed (⋂ j ∈ s, K j) :=
        isClosed_iInter fun j => isClosed_iInter fun _ => hk j
      obtain ⟨ν, hν, hpt⟩ := hclosed.isCompact.exists_mapClusterPt
        (u := average u) (f := atTop) (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall ha)))
      refine ⟨ν, mem_iInter₂.mpr fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact invariant_cluster _ μ ν hpt
      · exact mem_iInter₂.mp hν j hj
  obtain ⟨μ,hμ⟩ := hK
  refine ⟨μ, fun i => ⟨(hc i).measurable, ?_⟩⟩
  exact congrArg (fun ν : ProbabilityMeasure X => (ν : Measure X))
    (show F i μ = μ from mem_iInter.mp hμ i)

end Pythagorean.Invariant

