import Pythagorean.CodeBorel
import Pythagorean.CrossMatch

/-!
# A Borel test for a matched triple of phase names
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}
open Components

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

theorem ae_meas {ν : Y → Measure Z} [∀ y, IsProbabilityMeasure (ν y)]
    (hν : Measurable ν) {p : Y → Z → Prop} (hp : MeasurableSet {t : Y × Z | p t.1 t.2}) :
    MeasurableSet {y | ∀ᵐ z ∂ν y, p y z} := by
  classical
  let V := {t : Y × Z | ¬ p t.1 t.2}
  let f := V.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hp.compl
  have hm := expectation hν (f := fun y z => f (y,z)) hf
  have he : {y | ∀ᵐ z ∂ν y, p y z} = {y | (∫ z, f (y,z) ∂ν y) = 0} := by
    ext y
    let S := {z | ¬ p y z}
    have hs : MeasurableSet S := (measurable_const.prodMk measurable_id) hp.compl
    have he' : (fun z => f (y,z)) = S.indicator (fun _ => (1:ℝ)) := by
      funext z
      by_cases hz : p y z <;> simp [f,V,S,hz]
    simp only [mem_setOf_eq,ae_iff]
    rw [show (∫ z, f (y,z) ∂ν y) = ∫ z, S.indicator (fun _ => (1:ℝ)) z ∂ν y from
      congrArg (fun g : Z → ℝ => ∫ z, g z ∂ν y) he',integral_indicator hs,setIntegral_const,
      smul_eq_mul,mul_one,measureReal_eq_zero_iff]
  rw [he]
  exact measurableSet_eq_fun hm measurable_const

theorem flat_iff (μ : Measure Z) [IsProbabilityMeasure μ] (f : Z → Circle) :
    Flat μ f ↔ ∀ᵐ z ∂μ, (f z:ℂ) = phaseMean μ f := by
  constructor
  · rintro ⟨w,hw⟩
    have he : (fun z => (f z:ℂ)) =ᵐ[μ] fun _ => (w:ℂ) :=
      hw.mono fun _ h => congrArg (fun z : Circle => (z:ℂ)) h
    rw [phaseMean,integral_congr_ae he,integral_const,probReal_univ,one_smul]
    exact he
  intro he
  obtain ⟨u,hu⟩ := he.exists
  exact ⟨f u,he.mono fun z hz => Subtype.ext (hz.trans hu.symm)⟩

theorem flat_meas {ν : Y → Measure Z} [∀ y, IsProbabilityMeasure (ν y)]
    (hν : Measurable ν) {f : Y → Z → Circle} (hf : Measurable (uncurry f)) :
    MeasurableSet {y | Flat (ν y) (f y)} := by
  have hm : Measurable (fun p : Y × Z => (f p.1 p.2:ℂ)) :=
    (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).measurable.comp hf
  have hg : Measurable (fun y => phaseMean (ν y) (f y)) :=
    expectation hν (f := fun y z => (f y z:ℂ)) hm
  simp only [flat_iff]
  exact ae_meas hν (measurableSet_eq_fun hm (hg.comp measurable_fst))

abbrev Tuple := Three Name

def OnLaw (π₀ : Measure (Three X)) (a : Components.Order) (t : Tuple) : Prop :=
  Match π₀ a (decode t.1) (decode t.2.1) (decode t.2.2)

theorem on_law_meas {ν : Y → Measure (Three X)} [∀ y, IsProbabilityMeasure (ν y)]
    (hν : Measurable ν) (a : Components.Order) {t : Y → Tuple} (ht : Measurable t) :
    MeasurableSet {y | OnLaw (ν y) a (t y)} := by
  have hv {c : Y → Name} (hc : Measurable c) (i : Position) :
      Measurable (fun p : Y × Three X => decode (c p.1) (i.view p.2)) :=
    compose_two (decode (X := X)) (decode_meas X) (hc.comp measurable_fst)
      ((view_meas i).comp measurable_snd)
  simp only [OnLaw,Match,decode_single,true_and]
  exact flat_meas hν (f := fun y => productAt a (decode (t y).1) (decode (t y).2.1)
    (decode (t y).2.2)) (((hv ht.fst a.i).mul (hv ht.snd.fst a.j)).mul (hv ht.snd.snd a.k))

def Legal (π₀ : Measure (Three X)) (b : Position → Measure X) (a : Components.Order)
    (t : Tuple) : Prop :=
  Valid (b a.i) t.1 ∧ Valid (b a.j) t.2.1 ∧ Valid (b a.k) t.2.2 ∧ OnLaw π₀ a t

theorem match_meas {ν : Y → Measure (Three X)} [∀ y, IsProbabilityMeasure (ν y)]
    (hν : Measurable ν) {b : Y → Position → Measure X} [∀ y i, IsProbabilityMeasure (b y i)]
    (hb : ∀ i, Measurable (fun y => b y i)) (a : Components.Order) {t : Y → Tuple}
    (ht : Measurable t) : MeasurableSet {y | Legal (ν y) (b y) a (t y)} :=
  (valid_meas (hb a.i) ht.fst).inter ((valid_meas (hb a.j) ht.snd.fst).inter
    ((valid_meas (hb a.k) ht.snd.snd).inter (on_law_meas hν a ht)))

end Pythagorean.Codes

