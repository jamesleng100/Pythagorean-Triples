import Pythagorean.Weights
import Pythagorean.Relative
import Pythagorean.Diagonal

/-!
# Functoriality of the weighted joining

Any measure preserving factor map intertwining the actions almost everywhere
intertwines shape joinings formed along the same filter. This allows a
projection identity on one extension to be used after adjoining a reference.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter Reference
open scoped Topology

variable {V Y ι : Type*} {W : MeasurableSpace V} {U Z : MeasurableSpace Y}
  [m : MeasurableSpace V] [n : MeasurableSpace Y] {ν : Measure V} {μ : Measure Y}
  {S : Action ν} {T : Action μ} {π : V → Y}
  {J : Joining ν} {L : Joining μ} {u : ι → Weights} {F : Filter ι}

theorem measurable_tripleMap (hp : Measurable π) : Measurable (tripleMap π) :=
  (hp.comp measurable_fst).prodMk ((hp.comp (measurable_fst.comp measurable_snd)).prodMk
    (hp.comp (measurable_snd.comp measurable_snd)))

theorem Weights.factor (w : Weights) (hp : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (S.T q v) = T.T q (π v))
    {E : Set (Three Y)} (hm : MeasurableSet E) :
    w.law S (tripleMap π ⁻¹' E) = w.law T E := by
  rw [w.apply_law S (measurable_tripleMap hp.measurable hm), w.apply_law T hm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hp.measure_preimage ((T.sample_measurable p) hm).nullMeasurableSet]
  congr 1
  apply measure_congr
  filter_upwards [he (posNat p.first),he (posNat p.second),he (posNat p.third)]
    with v ha hb hc
  change ((π (S.T (posNat p.first) v),π (S.T (posNat p.second) v),π (S.T (posNat p.third) v)) ∈ E) =
    ((T.T (posNat p.first) (π v),T.T (posNat p.second) (π v),T.T (posNat p.third) (π v)) ∈ E)
  rw [ha,hb,hc]

theorem WeightedLimit.factor [F.NeBot] (h : WeightedLimit S u F J)
    (h' : WeightedLimit T u F L) (hp : MeasurePreserving π ν μ)
    (he : ∀ q, ∀ᵐ v ∂ν, π (S.T q v) = T.T q (π v)) :
    MeasurePreserving (tripleMap π) J.law L.law := by
  have hm := measurable_tripleMap hp.measurable
  refine ⟨hm,Measure.ext_prod₃ ?_⟩
  intro A B C ha hb hc
  rw [Measure.map_apply hm (ha.prod (hb.prod hc))]
  have ht := h _ _ _ (hp.measurable ha) (hp.measurable hb) (hp.measurable hc)
  exact tendsto_nhds_unique ht ((h' A B C ha hb hc).congr' (Eventually.of_forall
    fun i => ((u i).factor hp he (ha.prod (hb.prod hc))).symm))

variable [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] in
theorem Relative.PreservesLaw.means {r : ℕ} {C : Y → Fin r} {d : Fin r → Y → ℝ}
    (h : Relative.PreservesLaw ν μ π W U)
    (hp : MeasurePreserving π ν μ) (hu : Measurable[W,U] π)
    (hc : Measurable C) (hd : Means μ U C d) :
    Means ν W (C ∘ π) (fun i => d i ∘ π) where
  measurable i := (hd.measurable i).comp hu
  integrable i := hp.integrable_comp_of_integrable (hd.integrable i)
  integral i A ha := by
    have hf : Integrable (flag C i) μ := flag_integrable hc i
    have hi := hd.integrable i
    have hz : Centered μ U (flag C i - d i) := by
      intro E he
      rw [integral_sub' hf.integrableOn hi.integrableOn, hd.integral i E he, sub_self]
    have hm := h _ (hf.sub hi) hz A ha
    change (∫ v in A, (flag C i ∘ π) v - (d i ∘ π) v ∂ν) = 0 at hm
    rw [integral_sub (hp.integrable_comp_of_integrable hf).integrableOn
      (hp.integrable_comp_of_integrable hi).integrableOn] at hm
    have heq : flag (C ∘ π) i = flag C i ∘ π := by
      funext v
      by_cases hv : C (π v) = i <;> simp [flag,hv]
    rw [heq]
    exact sub_eq_zero.mp hm


omit m n in
theorem flag_comp {r : ℕ} (C : Y → Fin r) (π : V → Y) (a : Fin r) :
    flag (C ∘ π) a = flag C a ∘ π := by
  funext v
  by_cases hv : C (π v) = a <;> simp [flag,hv]

theorem Projected.lift {r : ℕ} {C : Y → Fin r} (hpr : Projected L C Z)
    (hc : Measurable C) (hW : W ≤ m) (hU : U ≤ Z) (hZ : Z ≤ n)
    (hp : MeasurePreserving π ν μ) (hj : MeasurePreserving (tripleMap π) J.law L.law)
    (hl : Relative.PreservesLaw ν μ π W U) :
    Projected J (C ∘ π) (Relative.joint W Z π) := by
  intro a
  let g := μ[flag C a | Z]
  let H (t : Three Y) := flag C a (left t) * (g (mid t) * flag C a (right t))
  have hf : Measurable (flag C a) :=
    measurable_const.indicator (measurableSet_eq_fun hc measurable_const)
  have hg : Measurable g := stronglyMeasurable_condExp.measurable.mono hZ le_rfl
  have hH : Measurable H :=
    (hf.comp measurable_fst).mul ((hg.comp (measurable_fst.comp measurable_snd)).mul
      (hf.comp (measurable_snd.comp measurable_snd)))
  have hInt : (∫ t, H t ∂L.law) = ∫ t, H (tripleMap π t) ∂J.law := by
    rw [← hj.map_eq, integral_map hj.measurable.aemeasurable hH.aestronglyMeasurable]
  have ha : MeasurableSet {v | C v = a} := measurableSet_eq_fun hc measurable_const
  have hb : MeasurableSet (sameBox C a) := ha.prod (ha.prod ha)
  have hbox : J.law.real (sameBox (C ∘ π) a) = L.law.real (sameBox C a) :=
    congrArg ENNReal.toReal (hj.measure_preimage hb.nullMeasurableSet)
  have htest : g ∘ π =ᵐ[ν] ν[flag (C ∘ π) a | Relative.joint W Z π] := by
    rw [flag_comp]
    exact hl.projection hW hU hZ hp (flag_integrable hc a)
  refine hbox.trans ((hpr a).trans (hInt.trans ?_))
  apply integral_congr_ae
  filter_upwards [J.snd.quasiMeasurePreserving.ae htest] with t ht
  change flag C a (π (left t)) * ((g ∘ π) (mid t) * flag C a (π (right t))) = _
  rw [ht, flag_comp]
  rfl

end Pythagorean

