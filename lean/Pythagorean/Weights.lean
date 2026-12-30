import Pythagorean.Weak
import Pythagorean.Support

/-!
# Weighted shape joinings

Every finite distribution of Euclidean parameters gives a joining. Along
any ultrafilter the distributions have a common limit on all measurable
rectangles. The conclusion is independent of the arithmetic choice of weights.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

structure Weights where
  shapes : Finset Param
  mass : Param → ℝ≥0∞
  total : ∑ p ∈ shapes, mass p = 1

variable {V : Type*} [MeasurableSpace V] {ν : Measure V} (S : Action ν)

theorem Action.sample_measurable (p : Param) : Measurable (S.sample p) :=
  (S.preserves _).measurable.prodMk
    ((S.preserves _).measurable.prodMk (S.preserves _).measurable)

namespace Weights

variable (w : Weights)

def law : Measure (Three V) :=
  ∑ p ∈ w.shapes, w.mass p • ν.map (S.sample p)

theorem apply_law {U : Set (Three V)} (hu : MeasurableSet U) :
    w.law S U = ∑ p ∈ w.shapes, w.mass p * ν (S.sample p ⁻¹' U) := by
  unfold law
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (S.sample_measurable p) hu]

theorem marginal {a : Three V → V} (ha : Measurable a)
    (h : ∀ p, MeasurePreserving (a ∘ S.sample p) ν ν) :
    MeasurePreserving a (w.law S) ν := by
  refine ⟨ha,?_⟩
  ext U hU
  rw [Measure.map_apply ha hU, w.apply_law S (ha hU)]
  calc
    _ = ∑ p ∈ w.shapes, w.mass p * ν U := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact congrArg (w.mass p * ·) ((h p).measure_preimage hU.nullMeasurableSet)
    _ = ν U := by rw [← Finset.sum_mul, w.total, one_mul]

variable [IsProbabilityMeasure ν]

instance probability : IsProbabilityMeasure (w.law S) where
  measure_univ := by
    rw [w.apply_law S MeasurableSet.univ]
    simpa using w.total

def joining : Joining ν where
  law := w.law S
  fst := w.marginal S measurable_fst (fun p => S.preserves (posNat p.first))
  snd := w.marginal S (measurable_fst.comp measurable_snd)
    (fun p => S.preserves (posNat p.second))
  thd := w.marginal S (measurable_snd.comp measurable_snd)
    (fun p => S.preserves (posNat p.third))

theorem supported : (w.joining S).Supported S := by
  intro A B C ha hb hc h
  by_contra! he
  have hn : ∀ p, ν (S.sample p ⁻¹' (A ×ˢ (B ×ˢ C))) = 0 :=
    fun p => nonpos_iff_eq_zero.mp (he p)
  change 0 < w.law S (A ×ˢ (B ×ˢ C)) at h
  rw [w.apply_law S (ha.prod (hb.prod hc))] at h
  simp [hn] at h

end Weights


variable {ι : Type*}

def WeightedLimit (u : ι → Weights) (F : Filter ι) (J : Joining ν) : Prop :=
  ∀ A B C : Set V, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    Tendsto (fun i => (u i).law S (A ×ˢ (B ×ˢ C))) F (𝓝 (J.law (A ×ˢ (B ×ˢ C))))

variable [IsProbabilityMeasure ν]

theorem WeightedLimit.supported {u : ι → Weights} {F : Filter ι} [F.NeBot] {J : Joining ν}
    (h : WeightedLimit S u F J) : J.Supported S := by
  intro A B C ha hb hc hp
  obtain ⟨i, hi⟩ := ((h A B C ha hb hc).eventually (Ioi_mem_nhds hp)).exists
  exact (u i).supported S A B C ha hb hc hi

theorem exists_weighted_joining [TopologicalSpace V] [CompactSpace V]
    [MetrizableSpace V] [BorelSpace V] (u : ι → Weights) (U : Ultrafilter ι) :
    ∃ J : Joining ν, WeightedLimit S u U J ∧ J.Supported S := by
  obtain ⟨J,hJ⟩ := Joining.exists_limit (fun i => (u i).joining S) U
  have hw : WeightedLimit S u U J :=
    fun _ _ _ ha hb hc => Joining.tendsto_boxes hJ ha hb hc
  exact ⟨J,hw,hw.supported S⟩

end Pythagorean

