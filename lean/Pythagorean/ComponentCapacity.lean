import Pythagorean.ComponentLimits
import Pythagorean.LawCorrelations

/-!
# A bounded cost for comparing translates on a component

The integrand is defined from the kernel and the transformations. It
does not depend on the outer measure used to integrate the cost.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set Relative
open scoped ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] {K : Kernel X X} [IsMarkovKernel K]
  {τ : D → X → X} {f : X → ℝ}
  (hm : ∀ q, Measurable (τ q)) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)

def edge (τ : D → X → X) (f : X → ℝ) (p q : Param) (y : X) :=
  f (τ (legTwo p) y) * f (τ (legTwo q) y)

def cap (K : Kernel X X) (τ : D → X → X) (f : X → ℝ) (p q : Param) (x : X) :=
  |∫ y, edge τ f p q y ∂K x|

def total (K : Kernel X X) (τ : D → X → X) (f : X → ℝ) (w : Weights) (x : X) :=
  doubleMean w fun p q => cap K τ f p q x

include hm hf in
theorem edge_meas (p q) : Measurable (edge τ f p q) := (hf.comp (hm _)).mul (hf.comp (hm _))

include hb in
theorem edge_bound (τ : D → X → X) (p q x) : |edge τ f p q x| ≤ 1 := by
  rw [edge,abs_mul]
  exact mul_le_one₀ (hb _) (abs_nonneg _) (hb _)

include hm hf in
theorem cap_meas (K : Kernel X X) (p q) : Measurable (cap K τ f p q) :=
  (edge_meas hm hf p q).stronglyMeasurable.integral_kernel.measurable.abs

include hm hf hb

theorem cap_bound (K : Kernel X X) [IsMarkovKernel K] (p q x) : |cap K τ f p q x| ≤ 1 := by
  rw [cap,abs_abs]
  exact bounded_average (edge_meas hm hf p q) (edge_bound hb τ p q)

theorem total_bound (K : Kernel X X) [IsMarkovKernel K] (w : Weights) (x : X) :
    total K τ f w x ≤ 1 := by
  refine (w.mean_mono (g := fun _ => 1) fun p => ?_).trans_eq (w.mean_const _)
  exact (w.mean_mono (g := fun _ => 1) fun q =>
    (le_abs_self _).trans (cap_bound hm hf hb K p q x)).trans_eq (w.mean_const _)

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem total_integral (K : Kernel X X) [IsMarkovKernel K] (w : Weights) :
    (∫ x, total K τ f w x ∂μ) = doubleMean w (fun p q => ∫ x, cap K τ f p q x ∂μ) := by
  have hi (p q) : Integrable (cap K τ f p q) μ :=
    bounded_int (cap_meas hm hf K p q) (cap_bound hm hf hb K p q)
  refine (w.integral_mean (fun p => w.integrable_mean (hi p))).trans ?_
  exact w.mean_congr fun p _ => w.integral_mean (hi p)

omit hm in
theorem cap_majorizes {T : Action μ} (hs : K ∘ₘ μ = μ) {ι : Type} (w : Family ι)
    (hr : w.r = legTwo) :
    Majorized μ id (Family.translates w T f) (fixed μ K)
      (fun p q => ∫ x, cap K T.T f p q x ∂μ) := by
  intro p q A ha
  have hm (q) := (T.preserves q).measurable
  have he : Integrable (edge T.T f p q) μ :=
    bounded_int (edge_meas hm hf p q) (edge_bound hb T.T p q)
  have hi : Integrable (cap K T.T f p q) μ :=
    bounded_int (cap_meas hm hf K p q) (cap_bound hm hf hb K p q)
  simp only [Family.translates,hr,Function.comp_apply,preimage_id]
  refine (integral_fixed hs ha he).trans_le ?_
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_integral_le_integral_norm _).trans (by
      simp only [Real.norm_eq_abs]
      exact setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _))))

end Pythagorean.Components

