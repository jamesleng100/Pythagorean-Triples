import Pythagorean.LawSixMixing
import Pythagorean.AverageEnergy

/-!
# Unconditional independence of two coordinates with Haar ratio
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory Set Joint Spectrum Successive Sieve
open scoped InnerProductSpace Topology ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Action μ} {J : Joining μ} {F : Filter Five} [F.NeBot]
  {i j : Position} {A B : Set X}

theorem haar_pairing (h : WeightedLimit T weights F J) (hp : F ≤ five)
    (hr : HaarLimit (i.quot j)) (he : Invariant.JointlyErgodic T.T μ)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∫ t in j.view ⁻¹' B, centre μ ha (i.view t) ∂J.law) = 0 := by
  let v := centre μ ha
  have hi : Integrable (⇑v) μ := (Lp.memLp v).integrable fact_one_le_two_ennreal.elim
  have hl := i.integral_limit j h .univ .univ .univ hb hi
  have hu : (univ ×ˢ (univ ×ˢ univ) : Set (Three X)) = univ := by simp
  rw [hu,inter_univ] at hl
  refine tendsto_nhds_unique hl ?_
  have ht := ((ergodic_mean hr he ha).mono_left hp).inner
    (tendsto_const_nhds (x := event μ hb))
  rw [inner_zero_left] at ht
  refine ht.congr' (Eventually.of_forall fun k => ?_)
  rw [Unitary.inner_avg]
  refine (weights k).mean_congr fun p _ => ?_
  rw [real_inner_comm,event_integral]
  have hh : (∫ x in B, (T.koopman.T (i.quot j p) v) x ∂μ) =
      ∫ x in B, v (T.T (i.quot j p) x) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (T.koopman_apply _ _))
  refine hh.trans ?_
  rw [← (T.preserves (j.scale p)).setIntegral_preimage_emb (T.embedding _)]
  have hE : T.sample p ⁻¹' (j.view ⁻¹' B) = T.T (j.scale p) ⁻¹' B := by
    ext x
    simp only [mem_preimage,Position.sample]
  simp only [hE,Position.cancel]

theorem independent (h : WeightedLimit T weights F J) (hp : F ≤ five)
    (hr : HaarLimit (i.quot j)) (he : Invariant.JointlyErgodic T.T μ) :
    MeasurePreserving (fun t => (i.view t,j.view t)) J.law (μ.prod μ) := by
  have hm := (i.marginal J).measurable.prodMk (j.marginal J).measurable
  refine ⟨hm,Measure.ext_prod ?_⟩
  intro A B ha hb
  have hx := haar_pairing h hp hr he ha hb
  have hd : (fun x => centre μ ha (i.view x)) =ᵐ[J.law]
      fun x => (i.view ⁻¹' A).indicator (fun _ => (1:ℝ)) x - μ.real A := by
    filter_upwards [(i.marginal J).quasiMeasurePreserving.ae (centre_apply ha)] with x h
    by_cases hn : i.view x ∈ A <;> simp [h,hn]
  have hm' := (i.marginal J).measurable ha
  rw [integral_congr_ae (ae_restrict_of_ae hd),
    integral_sub ((integrable_const _).indicator hm').integrableOn (integrable_const _),
    setIntegral_indicator hm',setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    mul_one,inter_comm] at hx
  rw [Measure.map_apply hm (ha.prod hb),Measure.prod_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,mul_comm]
  have he' : J.law.real (j.view ⁻¹' B) = μ.real B :=
    congrArg ENNReal.toReal ((j.marginal J).measure_preimage hb.nullMeasurableSet)
  rw [he'] at hx
  exact sub_eq_zero.mp hx

theorem first_two (h : WeightedLimit T weights F J) (hp : F ≤ five)
    (hs : Cube.Structure) (he : Invariant.JointlyErgodic T.T μ) :
    MeasurePreserving (fun t => (left t,mid t)) J.law (μ.prod μ) :=
  independent (i := .first) (j := .second) h hp (ratio_haar hs) he

end Pythagorean.Components

