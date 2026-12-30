import Pythagorean.Joining

/-!
# Compactness and rectangular convergence of joinings

Weak convergence plus the three fixed marginals gives convergence on all
measurable rectangles, without any continuity assumption on their sides.
-/

noncomputable section

namespace Pythagorean.Joining

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

variable {V : Type*} [MeasurableSpace V] {ν : Measure V}

def probLaw (J : Joining ν) : ProbabilityMeasure (Three V) := ⟨J.law, J.prob⟩

/-- An upper bound for a box using an approximation on each side. -/
theorem box_le (J : Joining ν) {A B C A' B' C' : Set V}
    (ha : MeasurableSet (A \ A')) (hb : MeasurableSet (B \ B'))
    (hc : MeasurableSet (C \ C')) :
    J.law (A ×ˢ (B ×ˢ C)) ≤ J.law (A' ×ˢ (B' ×ˢ C')) +
      ν (A \ A') + ν (B \ B') + ν (C \ C') := by
  let U := A' ×ˢ (B' ×ˢ C')
  let D₁ := left ⁻¹' (A \ A')
  let D₂ := mid ⁻¹' (B \ B')
  let D₃ := right ⁻¹' (C \ C')
  have h : A ×ˢ (B ×ˢ C) ⊆ U ∪ D₁ ∪ D₂ ∪ D₃ := by
    rintro ⟨a,b,c⟩ ⟨h₁,h₂,h₃⟩
    by_cases h₄ : a ∈ A'
    · by_cases h₅ : b ∈ B'
      · by_cases h₆ : c ∈ C'
        · exact Or.inl (Or.inl (Or.inl ⟨h₄,h₅,h₆⟩))
        · exact Or.inr ⟨h₃,h₆⟩
      · exact Or.inl (Or.inr ⟨h₂,h₅⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨h₁,h₄⟩))
  rw [← J.fst.measure_preimage ha.nullMeasurableSet,
    ← J.snd.measure_preimage hb.nullMeasurableSet,
    ← J.thd.measure_preimage hc.nullMeasurableSet]
  exact (measure_mono h).trans <| (measure_union_le _ _).trans <|
    add_le_add ((measure_union_le _ _).trans <|
      add_le_add (measure_union_le _ _) le_rfl) le_rfl

theorem three_errors {a b : ℝ≥0∞} (h : a < b) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ a + ε + ε + ε < b := by
  let f : ℝ → ℝ≥0∞ := ENNReal.ofReal
  have hf : Continuous f := ENNReal.continuous_ofReal
  have hc : Continuous (fun t : ℝ => a + f t + f t + f t) := by fun_prop
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), a + f t + f t + f t < b :=
    (hc.tendsto 0).eventually (Iio_mem_nhds (by simpa [f] using h))
  obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))).exists
  exact ⟨f t, ENNReal.ofReal_pos.mpr ht, ht'⟩

variable [TopologicalSpace V] [CompactSpace V] [MetrizableSpace V] [BorelSpace V]
  {ι : Type*} {F : Filter ι} [F.NeBot]

omit [F.NeBot] in
theorem tendsto_boxes [IsFiniteMeasure ν] {u : ι → Joining ν} {J : Joining ν}
    (h : Tendsto (fun i => (u i).probLaw) F (𝓝 J.probLaw))
    {A B C : Set V} (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    Tendsto (fun i => (u i).law (A ×ˢ (B ×ˢ C))) F (𝓝 (J.law (A ×ˢ (B ×ˢ C)))) := by
  apply tendsto_order.mpr
  constructor
  · intro a hlt
    obtain ⟨ε,he,hε⟩ := three_errors hlt
    obtain ⟨U,hU,ho,_,hu⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top ν _) he.ne'
    obtain ⟨W,hW,hw,_,hw'⟩ := hb.exists_isOpen_sdiff_lt (measure_ne_top ν _) he.ne'
    obtain ⟨Z,hZ,hz,_,hz'⟩ := hc.exists_isOpen_sdiff_lt (measure_ne_top ν _) he.ne'
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (ho.prod (hw.prod hz))
    have hsub : A ×ˢ (B ×ˢ C) ⊆ U ×ˢ (W ×ˢ Z) :=
      prod_mono hU (prod_mono hW hZ)
    have h' := hε.trans_le ((measure_mono hsub).trans hlim)
    filter_upwards [eventually_lt_of_lt_liminf h'] with i hi
    by_contra! hia
    exact hi.not_ge (((u i).box_le (ho.measurableSet.inter (ha.compl)) (hw.measurableSet.inter (hb.compl))
      (hz.measurableSet.inter (hc.compl))).trans
        (add_le_add (add_le_add (add_le_add hia hu.le) hw'.le) hz'.le))
  · intro b hlt
    obtain ⟨c,hc',hcb⟩ := exists_between hlt
    obtain ⟨ε,he,hcl⟩ := three_errors hcb
    obtain ⟨U,hU,hu,hu'⟩ := ha.exists_isClosed_sdiff_lt (measure_ne_top ν _) he.ne'
    obtain ⟨W,hW,hw,hw'⟩ := hb.exists_isClosed_sdiff_lt (measure_ne_top ν _) he.ne'
    obtain ⟨Z,hZ,hz,hz'⟩ := hc.exists_isClosed_sdiff_lt (measure_ne_top ν _) he.ne'
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (hu.prod (hw.prod hz))
    have hsub : U ×ˢ (W ×ˢ Z) ⊆ A ×ˢ (B ×ˢ C) :=
      prod_mono hU (prod_mono hW hZ)
    have hl := hlim.trans (measure_mono (μ := J.law) hsub)
    filter_upwards [eventually_lt_of_limsup_lt (hl.trans_lt hc')] with i hi
    exact (((u i).box_le (ha.inter (hu.measurableSet.compl)) (hb.inter (hw.measurableSet.compl))
      (hc.inter (hz.measurableSet.compl))).trans
        (add_le_add (add_le_add (add_le_add hi.le hu'.le) hw'.le) hz'.le)).trans_lt hcl


theorem limit_marginal [IsProbabilityMeasure ν] {u : ι → Joining ν}
    {P : ProbabilityMeasure (Three V)} (h : Tendsto (fun i => (u i).probLaw) F (𝓝 P))
    {a : Three V → V} (ha : Continuous a)
    (hu : ∀ i, MeasurePreserving a (u i).law ν) : MeasurePreserving a (P : Measure _) ν := by
  let Q : ProbabilityMeasure V := ⟨ν, inferInstance⟩
  have h1 := ((ProbabilityMeasure.continuous_map ha).tendsto P).comp h
  have he (i : ι) : (u i).probLaw.map ha.measurable.aemeasurable = Q :=
    ProbabilityMeasure.toMeasure_injective (hu i).map_eq
  have h2 : Tendsto (fun i => (u i).probLaw.map ha.measurable.aemeasurable) F (𝓝 Q) := by
    simp_rw [he]
    exact tendsto_const_nhds
  exact ⟨ha.measurable,
    congrArg (fun R : ProbabilityMeasure V => (R : Measure V)) (tendsto_nhds_unique h1 h2)⟩

theorem exists_limit [IsProbabilityMeasure ν] (u : ι → Joining ν) (U : Ultrafilter ι) :
    ∃ J : Joining ν, Tendsto (fun i => (u i).probLaw) U (𝓝 J.probLaw) := by
  obtain ⟨P,_,hP⟩ := isCompact_univ.ultrafilter_le_nhds
    (U.map fun i => (u i).probLaw) (by simp)
  have h : Tendsto (fun i => (u i).probLaw) U (𝓝 P) := hP
  let J : Joining ν := {
    law := P
    fst := limit_marginal h continuous_fst (fun i => (u i).fst)
    snd := limit_marginal h (continuous_fst.comp continuous_snd) (fun i => (u i).snd)
    thd := limit_marginal h (continuous_snd.comp continuous_snd) (fun i => (u i).thd)
  }
  exact ⟨J, h⟩

end Pythagorean.Joining

