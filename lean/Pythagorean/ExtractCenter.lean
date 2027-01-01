import Pythagorean.ExtractInside
import Pythagorean.LineProjectionCriterion

/-!
# A nonzero fibre coefficient witnesses failure of centring
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {W U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

variable {f : X → ℝ} {w v : Space μ}

theorem center_pairing (hW : W ≤ m) (hf : Integrable f μ) (hc : Centered μ W f)
    (hw : ⇑w =ᵐ[μ] fun x => (f x:ℂ)) {g : X → ℂ} (hg : Disk W g) (hv : ⇑v =ᵐ[μ] g) :
    ⟪v,w⟫_ℂ = 0 := by
  have he {r : X → ℝ} (hr : Bounded W r) : (∫ x, r x * f x ∂μ) = 0 := by
    refine hc.annihilates hW hf hr.meas ?_
    rw [mul_comm]
    exact hf.mul_bdd (c := 1) (hr.mono hW).meas.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hr.bound x)
  have hs : Disk W (fun x => conj (g x)) := by
    letI : MeasurableSpace X := W
    exact hg.star
  have hr : Bounded W (fun x => (conj (g x)).re) := by
    letI : MeasurableSpace X := W
    exact hs.re
  have hm : Bounded W (fun x => (conj (g x)).im) := by
    letI : MeasurableSpace X := W
    exact hs.im
  have hi := L2.integrable_inner (𝕜 := ℂ) v w
  rw [L2.inner_def]
  apply Complex.ext
  · refine (integral_re hi).symm.trans (Eq.trans ?_ (he hr))
    apply integral_congr_ae
    filter_upwards [hv,hw] with x hx ht
    rw [RCLike.inner_apply',hx,ht]
    change (conj (g x) * (f x:ℂ)).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine (integral_im hi).symm.trans (Eq.trans ?_ (he hm))
  apply integral_congr_ae
  filter_upwards [hv,hw] with x hx ht
  rw [RCLike.inner_apply',hx,ht]
  change (conj (g x) * (f x:ℂ)).im = _
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]

variable [StandardBorelSpace X]

theorem Piece.center_zero (s : Piece μ hu) (hf : Integrable f μ)
    (hw : ⇑w =ᵐ[μ] fun x => (f x:ℂ)) (hc : Centered μ (onePhase U s.φ) f) :
    ∀ᵐ x ∂μ, x ∈ s.S → s.coef w x = 0 := by
  apply s.coef_ae
  intro E hE
  let W := onePhase U s.φ
  letI : MeasurableSpace X := m
  have hW : W ≤ m := sup_le hu s.meas.comap_le
  refine center_pairing hW hf hc hw ?_ (s.cut E hE).vec_ae
  have hh : Measurable[W,circleSpace] s.φ := Measurable.of_comap_le le_sup_right
  have he : MeasurableSet[W] (s.S ∩ E) := (show U ≤ W from le_sup_left) _ (s.known.inter hE)
  letI : MeasurableSpace X := W
  exact (disk_circle hh).cut he

theorem Piece.detected_ae (s : Piece μ hu) (hf : Integrable f μ)
    (hw : ⇑w =ᵐ[μ] fun x => (f x:ℂ)) :
    ∀ᵐ x ∂μ, x ∈ s.S → s.coef w x ≠ 0 → ¬ Centered μ (onePhase U s.φ) f := by
  by_cases hc : Centered μ (onePhase U s.φ) f
  · exact (s.center_zero hf hw hc).mono fun x hx hs hn => (hn (hx hs)).elim
  exact Eventually.of_forall fun _ _ _ => hc

end Pythagorean.Extraction

