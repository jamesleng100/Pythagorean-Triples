import Pythagorean.CrossEnergy
import Pythagorean.CrossMask
import Pythagorean.CrossTensor
import Pythagorean.CrossAverages
import Pythagorean.CrossRestrict

/-!
# Compact averages from a product marginal
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure Ω} {μ : Measure X} {ν : Measure Y}
  {a : Ω → X} {b : Ω → Y}

variable [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem block_compact (ha : MeasurePreserving a σ μ) (hb : MeasurePreserving b σ ν)
    (h : MeasurePreserving (fun t => (a t,b t)) σ (μ.prod ν))
    {S : Set Ω} (hs : MeasurableSet S) : IsCompactOperator (block ha hb hs) := by
  refine compact_of_kernel _ (fun u v => lift h (tensor u v))
    (indicatorConstLp 2 hs (measure_ne_top σ S) (1:ℂ)) ?_ ?_
  · intro u v w z
    rw [lift_inner,tensor_inner]
  intro u v
  rw [← inner_conj_symm,L2.inner_indicatorConstLp_one,← integral_conj,block_inner]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (tensor_at h u v)] with t ht
  simp only [ht,coeff,map_mul,starRingEnd_apply,star_star]

variable {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B] {F : X → B →L[ℂ] A}

def Expansion.compress (d : Expansion μ F) (V : Submodule ℂ B) (W : Submodule ℂ A)
    [CompleteSpace V] [CompleteSpace W] :
    Expansion μ (fun x => Cross.compress V W (F x)) where
  block i := Cross.compress V W (d.block i)
  compact i := ((d.compact i).comp_clm V.subtypeL).clm_comp W.orthogonalProjectionOnto
  mean i u v := by
    change ⟪u,W.orthogonalProjectionOnto (d.block i v)⟫_ℂ =
      ∫ x in i.val, ⟪u,W.orthogonalProjectionOnto (F x v)⟫_ℂ ∂μ
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact d.mean i _ _
  integrable u v := by
    change Integrable (fun x => ⟪u,W.orthogonalProjectionOnto (F x v)⟫_ℂ) μ
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact d.integrable _ _

end Pythagorean.Cross

