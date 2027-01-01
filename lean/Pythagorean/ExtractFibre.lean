import Pythagorean.CrossFinish
import Pythagorean.CrossMatch

/-!
# Two vanishing tests for the integral on a single conditional triple
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

open ContinuousLinearMap

abbrev middle := Components.Order.natural.first

def form (ν : Measure (Three X)) (C : Set X) (f g : X → ℂ) :=
  ∫ y in right ⁻¹' C, f (left y) * g (mid y) ∂ν

variable [StandardBorelSpace X] {ν : Measure (Three X)} [IsProbabilityMeasure ν]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]
  (h : Pairs ν b) {C : Set X} (hC : MeasurableSet C)

include h hC

theorem test_zero {f g : X → ℂ} (hf : MemLp f 2 (b .first))
    {w : Space (b .second)} (hw : w ∈ (tested ν b middle)ᗮ)
    (hg : ⇑w =ᵐ[b .second] g) : form ν C f g = 0 := by
  have hm : MemLp (fun x => conj (f x)) 2 (b .first) := by
    rw [memLp_two_iff_integrable_sq_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)]
    simp only [Complex.norm_conj]
    exact (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  let v := hm.toLp _
  have he : ∀ᵐ x ∂b .third, transition ν b middle.outside x w = 0 := by
    unfold tested at hw
    rw [active_orthogonal] at hw
    change ∀ᵐ x ∂b .third, (((transition ν b middle.outside x)†)†) w = 0 at hw
    simpa only [adjoint_adjoint] using hw
  let S : Events X := ⟨C,hC⟩
  have hz : ⟪v,(expansion h middle.outside).block S w⟫_ℂ = 0 := by
    refine ((expansion h middle.outside).mean S v w).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    erw [hx,inner_zero_right]
    rfl
  change ⟪v,Cross.block (h.marginal .first) (h.marginal .second) ((view_meas .third) hC) w⟫_ℂ = 0 at hz
  rw [block_inner] at hz
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  have hv : ⇑v =ᵐ[b .first] fun x => conj (f x) := hm.coeFn_toLp
  filter_upwards [ae_restrict_of_ae ((h.marginal .first).quasiMeasurePreserving.ae hv),
    ae_restrict_of_ae ((h.marginal .second).quasiMeasurePreserving.ae hg)] with y hy ht
  rw [coeff,hy,ht,starRingEnd_self_apply]
  rfl

theorem match_zero {f g r : X → Circle} (hm : Match ν Components.Order.natural f g r)
    {w : Space (b .first)} (hw : ⟪circ (b .first) hm.1,w⟫_ℂ = 0)
    {u : X → ℂ} (hu : ⇑w =ᵐ[b .first] u) :
    form ν C u (fun x => (g x:ℂ)) = 0 := by
  obtain ⟨hf,hg,hr,c,hc⟩ := hm
  have he : ∀ᵐ y ∂ν, (g (mid y))⁻¹ = f (left y) * (r (right y) / c) := by
    filter_upwards [hc] with y hy
    change f (left y) * g (mid y) * r (right y) = c at hy
    rw [← hy,← mul_div_assoc,eq_comm,div_eq_iff_eq_mul,mul_comm (f (left y)) (g (mid y)),
      ← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
  let S : Events X := ⟨C,hC⟩
  have hz := relation_block h Components.Order.natural hf hg.inv (hr.div_const c) he w S
  erw [hw,zero_mul] at hz
  change ⟪circ (b .second) hg.inv,
    Cross.block (h.marginal .second) (h.marginal .first) ((view_meas .third) hC) w⟫_ℂ = 0 at hz
  rw [block_inner] at hz
  refine Eq.trans ?_ hz
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((h.marginal .first).quasiMeasurePreserving.ae hu),
    ae_restrict_of_ae ((h.marginal .second).quasiMeasurePreserving.ae (circ_apply hg.inv))]
    with y hy ht
  rw [coeff,ht,hy,Pi.inv_apply,Circle.coe_inv_eq_conj,starRingEnd_self_apply,mul_comm]
  rfl

end Pythagorean.Extraction

