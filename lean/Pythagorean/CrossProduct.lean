import Pythagorean.ComponentRefine

/-!
# Product laws on the conditional fibres
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Relative
open scoped ProbabilityTheory ENNReal

variable {X Y Z : Type} {V : MeasurableSpace X} {U : MeasurableSpace Y} {W : MeasurableSpace Z}
  [m : MeasurableSpace X] [n : MeasurableSpace Y]
  [k : MeasurableSpace Z] {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : Measure Y} [IsProbabilityMeasure ν] {ρ : Measure Z} [IsProbabilityMeasure ρ]
  {π : X → Y} {σ : X → Z}

theorem product_of_kernel {K : Kernel X X} [IsMarkovKernel K]
    (hs : K ∘ₘ μ = μ) (hp : Measurable π) (hq : MeasurePreserving σ μ ρ)
    (hm : Measurable[fixed μ K,k] σ)
    (he : ∀ᵐ x ∂μ, MeasurePreserving π (K x) ν) :
    MeasurePreserving (fun x => (π x,σ x)) μ (ν.prod ρ) := by
  have hj := hp.prodMk hq.measurable
  refine ⟨hj,Measure.ext_prod ?_⟩
  intro A B ha hb
  have hr := integral_fixed hs (hm hb) (ind_integrable (hp ha))
  have hh : (∫ x in σ ⁻¹' B, ∫ y, ind (π ⁻¹' A) y ∂K x ∂μ) =
      ∫ _ in σ ⁻¹' B, ν.real A ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    rw [ind_integral (hp ha)]
    exact congrArg ENNReal.toReal (hx.measure_preimage ha.nullMeasurableSet)
  have ht := hr.trans hh
  rw [ind,setIntegral_indicator (hp ha),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,inter_comm] at ht
  have hB : μ.real (σ ⁻¹' B) = ρ.real B :=
    congrArg ENNReal.toReal (hq.measure_preimage hb.nullMeasurableSet)
  rw [hB] at ht
  rw [Measure.map_apply hj (ha.prod hb),Measure.prod_prod]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,mul_comm]
  exact ht

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]

theorem product_over_base (hv : V ≤ m) (hu : U ≤ n) (hw : W ≤ k)
    (hp : MeasurePreserving π μ ν) (hq : MeasurePreserving σ μ ρ)
    (hp' : Measurable[V,U] π) (hq' : Measurable[V,W] σ)
    (he : PreservesLaw μ ν π (joint V k σ) U) (hf : PreservesLaw μ ρ σ V W) :
    ∀ᵐ x ∂μ, MeasurePreserving (fun y => (π y,σ y)) (conditional μ hv x)
      ((conditional ν hu (π x)).prod (conditional ρ hw (σ x))) := by
  have hV := joint_le hv le_rfl hq.measurable
  have hle := base_le V k σ
  have h₁ := project_kernel hV hu hp (hp'.mono hle le_rfl) he
  have h₂ := project_kernel hv hw hq hq' hf
  have h₃ := project_kernel hv hu hp hp' (he.restrict_base hle)
  filter_upwards [tower (μ := μ) hv hV hle,passes hv h₁,h₂,h₃,
    passes hv (adjoin_coordinate (μ := μ) hv hq.measurable),
    hp.quasiMeasurePreserving.ae (same_kernel (μ := ν) hu)] with x hx h1 h2 h3 ha hh
  refine product_of_kernel hx hp.measurable h2 ?_ ?_
  · intro B hb
    refine ⟨hq.measurable hb,?_⟩
    filter_upwards [ha] with y hy
    filter_upwards [hy] with z hz
    simp only [mem_preimage,hz]
  filter_upwards [h1,h3.quasiMeasurePreserving.ae hh] with y hy hz
  rw [← hz]
  exact hy

end Pythagorean.Components

