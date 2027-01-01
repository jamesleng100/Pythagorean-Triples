import Pythagorean.JointMixed
import Pythagorean.Koopman

/-!
# Indicator cuts and a single Pythagorean sample in L²
-/

noncomputable section

namespace Pythagorean.Joint

open Filter MeasureTheory Set Spectrum
open scoped Topology InnerProductSpace

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {B C : Set X}

def mask (hc : MeasurableSet C) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  ((Lp.memLp f).indicator hc).toLp _

theorem mask_apply (hc : MeasurableSet C) (f : Lp ℝ 2 μ) :
    ⇑(mask hc f) =ᵐ[μ] C.indicator (⇑f) :=
  ((Lp.memLp f).indicator hc).coeFn_toLp

def cut (μ : Measure X) {C : Set X} (hc : MeasurableSet C) : Cut (Lp ℝ 2 μ) where
  op := mask hc
  bounded f := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mask_apply hc f] with x hx
    by_cases hy : x ∈ C <;> simp [hx,hy]
  flip f g := by
    rw [L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [mask_apply hc f,mask_apply hc g] with x hx hy
    by_cases ha : x ∈ C
    · rw [hx,hy,indicator_of_mem ha,indicator_of_mem ha,real_inner_comm]
    simp [hx,hy,ha]

variable [IsProbabilityMeasure μ]

theorem mask_event (hb : MeasurableSet B) (hc : MeasurableSet C) :
    (cut μ hc).op (event μ hb) = event μ (hb.inter hc) := by
  apply Lp.ext
  change ⇑(mask hc (event μ hb)) =ᵐ[μ] _
  filter_upwards [mask_apply hc (event μ hb),event_apply (μ := μ) hb,
    event_apply (μ := μ) (hb.inter hc)] with x h₁ h₂ h₃
  by_cases hx : x ∈ C <;> by_cases hy : x ∈ B <;> simp [h₁,h₂,h₃,hx,hy]

theorem sample_pairing (S : Action μ) (p : Param) (f : Lp ℝ 2 μ)
    (hb : MeasurableSet B) (hc : MeasurableSet C) :
    (∫ x in S.sample p ⁻¹' (Prod.snd ⁻¹' (B ×ˢ C)), f (S.T (posNat p.first) x) ∂μ) =
      ⟪S.koopman.T (legOne p) f,(cut μ hc).op (S.koopman.T (legTwo p) (event μ hb))⟫_ℝ := by
  rw [S.koopman_indicator,mask_event,real_inner_comm,event_integral]
  let E := S.T (legTwo p) ⁻¹' B ∩ C
  let q := posNat p.third
  have hm : MeasurableSet E := ((S.preserves _).measurable hb).inter hc
  have hs : S.sample p ⁻¹' (Prod.snd ⁻¹' (B ×ˢ C)) = S.T q ⁻¹' E := by
    ext x
    simp only [Action.sample,mem_preimage,mem_prod,E,mem_inter_iff,← S.mul,legTwo,q,div_mul_cancel]
  have he : (∫ x in E, S.koopman.T (legOne p) f x ∂μ) =
      ∫ x in E, f (S.T (legOne p) x) ∂μ :=
    integral_congr_ae (ae_restrict_of_ae (S.koopman_apply (legOne p) f))
  rw [hs,he]
  have hi := (Lp.stronglyMeasurable f).measurable.comp (S.preserves (legOne p)).measurable
  have ht := setIntegral_map (μ := μ) (f := fun y => f (S.T (legOne p) y))
    hm hi.aestronglyMeasurable (S.preserves q).measurable.aemeasurable
  rw [(S.preserves q).map_eq] at ht
  simpa only [← S.mul,legOne,q,div_mul_cancel,Function.comp_apply] using ht.symm

end Pythagorean.Joint

