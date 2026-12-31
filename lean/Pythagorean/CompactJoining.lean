import Pythagorean.CompactApproach
import Pythagorean.LabelExtension

/-!
# Independence of the first slot on compact actions
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Relative Filter

variable {X ι : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Action μ} {u : ι → Weights} {P : Ultrafilter ι} {w : ℕ → Weights} {J : Joining μ}

theorem Joining.product_of_separated (J : Joining μ)
    (hs : Separated J.law left (tests J.law J.opposite Prod.snd) m) :
    J.law = μ.prod J.opposite := by
  apply Measure.ext_prod
  intro A B ha hb
  let D : Set (Three X) := Prod.snd ⁻¹' B
  let f := B.indicator (fun _ => (1:ℝ))
  have hd : MeasurableSet D := measurable_snd hb
  have hf : Integrable f J.opposite := (integrable_const _).indicator hb
  have ht := hs A ha _ ⟨f,hf,rfl⟩
  have he : f ∘ Prod.snd = D.indicator (fun _ => (1:ℝ)) := by
    funext t
    change B.indicator (fun _ => (1:ℝ)) t.2 = _
    by_cases h : t.2 ∈ B
    · rw [indicator_of_mem h,indicator_of_mem (show t ∈ D from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show t ∉ D from h)]
  rw [he] at ht
  unfold Relative.center at ht
  have hi : Integrable (D.indicator (fun _ => (1:ℝ))) J.law := (integrable_const _).indicator hd
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    setIntegral_indicator hd,integral_indicator hd,setIntegral_const,smul_eq_mul,mul_one,
    setIntegral_const,smul_eq_mul,mul_one] at ht
  rw [Measure.prod_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,← J.fst.measure_preimage ha.nullMeasurableSet,
    ← J.pair_proj.measure_preimage hb.nullMeasurableSet]
  exact sub_eq_zero.mp ht

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]

theorem WeightedLimit.compact_product (h : WeightedLimit S u (P : Filter ι) J)
    (hc : CompactAction S) (ho : OppositeProperty S w u P) :
    J.law = μ.prod J.opposite := by
  have hd := ho μ S id (MeasurePreserving.id _) (fun _ => Eventually.of_forall fun _ => rfl) J h
  have he' (q t) : Prod.snd (h.action.T q t) = h.pairAction.T q (Prod.snd t) := rfl
  have hh : Decomposition h.action w left (tests J.law J.opposite Prod.snd) := by
    rintro _ ⟨f,hf,rfl⟩ ε hε
    obtain ⟨g,hg,heq⟩ := hd f hf ε hε
    exact ⟨g ∘ Prod.snd,hg.pull J.pair_proj he',hg.products_in he',heq⟩
  have ht (q) : ∀ᵐ t ∂J.law, left (h.action.T q t) = S.T q (left t) :=
    Eventually.of_forall fun _ => rfl
  have hs := hh.separated (tests_centered J.pair_proj) J.fst ht
  exact J.product_of_separated fun _ ha => hs _ (hc.all w ha)

end Pythagorean
