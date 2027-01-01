import Pythagorean.CountingMap
import Pythagorean.CountingSigma

/-!
# The product of two counting lifts
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

namespace Enumeration

variable (b : Enumeration X I) (d : Enumeration Y J)

theorem over_param {W : Type} [MeasurableSpace W] {u : W → X} (hu : Measurable u)
    {f : W → X × I → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun w => b.fibreSum (f w) (u w)) := by
  unfold fibreSum
  refine Measurable.ennreal_tsum fun n => ?_
  have he : (fun w => (b.domain n).indicator (fun x => f w (b.graph n x)) (u w)) =
      (u ⁻¹' b.domain n).indicator (fun w => f w (b.graph n (u w))) := by
    funext w
    by_cases h : u w ∈ b.domain n <;> simp [h]
  rw [he]
  exact (hf.comp (measurable_id.prodMk ((b.graph_meas n).comp hu))).indicator
    (hu (b.domain_meas n))

def sumOver (d : Enumeration Y J) (f : (X × I) × (Y × J) → ℝ≥0∞) (p : X × I) (y : Y) :=
  d.fibreSum (fun q => f (p,q)) y

theorem sumOver_meas {f : (X × I) × (Y × J) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (d.sumOver f)) :=
  d.over_param measurable_snd (f := fun w q => f (w.1,q))
    (hf.comp (measurable_fst.fst.prodMk measurable_snd))

def double (f : (X × I) × (Y × J) → ℝ≥0∞) (p : X × Y) :=
  b.fibreSum (fun u => d.sumOver f u p.2) p.1

theorem double_meas {f : (X × I) × (Y × J) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (b.double d f) :=
  b.over_param measurable_fst (f := fun p u => d.sumOver f u p.2)
    ((d.sumOver_meas hf).comp (measurable_snd.prodMk measurable_fst.snd))

theorem lintegral_double {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : (X × I) × (Y × J) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ v, f v ∂(b.lift μ).prod (d.lift ν)) = ∫⁻ p, b.double d f p ∂μ.prod ν := by
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod_symm _ (b.double_meas d hf).aemeasurable]
  have he (u : X × I) : (∫⁻ v, f (u,v) ∂d.lift ν) = ∫⁻ y, d.sumOver f u y ∂ν :=
    d.lintegral_lift (f := fun v => f (u,v)) (hf.comp measurable_prodMk_left)
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := d.sumOver f) (d.sumOver_meas hf).aemeasurable]
  apply lintegral_congr_ae
  exact Eventually.of_forall fun y => b.lintegral_lift (f := fun u => d.sumOver f u y)
    ((d.sumOver_meas hf).comp measurable_prodMk_right)

end Enumeration
end Pythagorean

