import Pythagorean.CrossL2

/-!
# Rank-one kernels on an independent pair
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {σ : Measure Ω} {μ : Measure X} {ν : Measure Y}
  {a : Ω → X} {b : Ω → Y}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem tensor_mem (u : Space μ) (v : Space ν) :
    MemLp (fun p : X × Y => u p.1 * conj (v p.2)) 2 (μ.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : X × Y => u p.1 * conj (v p.2)) (μ.prod ν) :=
    ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
      measurePreserving_fst.quasiMeasurePreserving).mul
    ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
      measurePreserving_snd.quasiMeasurePreserving).star
  have h₁ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have h₂ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [norm_mul,RCLike.norm_conj,mul_pow] using h₁.mul_prod h₂

def tensor (u : Space μ) (v : Space ν) : Space (μ.prod ν) := (tensor_mem u v).toLp _

theorem tensor_apply (u : Space μ) (v : Space ν) :
    ⇑(tensor u v) =ᵐ[μ.prod ν] fun p => u p.1 * conj (v p.2) :=
  (tensor_mem u v).coeFn_toLp

theorem tensor_inner (u w : Space μ) (v z : Space ν) :
    ⟪tensor u v,tensor w z⟫_ℂ = ⟪u,w⟫_ℂ * ⟪z,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [tensor_apply u v,tensor_apply w z] with p hp hq
  simp only [hp,hq,RCLike.inner_apply',map_mul,starRingEnd_apply,star_star]
  ring

theorem tensor_at (h : MeasurePreserving (fun t => (a t,b t)) σ (μ.prod ν))
    (u : Space μ) (v : Space ν) :
    ⇑(lift h (tensor u v)) =ᵐ[σ] fun t => u (a t) * conj (v (b t)) := by
  filter_upwards [lift_apply h (tensor u v),h.quasiMeasurePreserving.ae (tensor_apply u v)]
    with t ht ht'
  exact ht.trans ht'

theorem lift_inner (ha : MeasurePreserving a σ μ) (u v : Space μ) :
    ⟪lift ha u,lift ha v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (Lp.compMeasurePreservingₗᵢ ℂ a ha).inner_map_map u v

end Pythagorean.Cross

