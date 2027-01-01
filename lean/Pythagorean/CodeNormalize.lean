import Pythagorean.CodeTest
import Pythagorean.CrossRay

/-!
# A unique choice of phase on each line
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace TopologicalSpace Filter Set Function Lines
open scoped Topology ENNReal ComplexConjugate

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

open Cross Metric
open scoped InnerProductSpace InnerProduct

variable {μ : Measure X} [IsProbabilityMeasure μ] {h g : X → Circle}

def Anchor (μ : Measure X) (h : X → Circle) : Prop :=
  ∃ j, score μ h j ≠ 0 ∧ (∀ i, score μ h i ≠ 0 → j ≤ i) ∧
    score μ h j = (‖score μ h j‖:ℂ)

theorem scaled (hh : Measurable h) (hg : Measurable g) {z : Circle}
    (he : circ μ hh = (z:ℂ) • circ μ hg) (j : ℕ) :
    score μ h j = (z:ℂ) * score μ g j := by
  rw [score_inner hh,score_inner hg,he,inner_smul_right]

theorem rotated {z : Circle} (hh : Measurable h) (hg : Measurable g)
    (he : ∀ᵐ x ∂μ, h x = z * g x) : circ μ hh = (z:ℂ) • circ μ hg := by
  apply Lp.ext
  filter_upwards [he,circ_apply (μ := μ) hh,circ_apply (μ := μ) hg,
    Lp.coeFn_smul (z:ℂ) (circ μ hg)] with x hx ha hb hs
  rw [ha,hs,Pi.smul_apply,hb,hx,Circle.coe_mul,smul_eq_mul]

theorem normalize (μ : Measure X) [IsProbabilityMeasure μ] (hh : Measurable h) :
    ∃ z : Circle, Anchor μ (fun x => z * h x) := by
  classical
  let j := Nat.find (some_score μ hh)
  let s := score μ h j
  have hs : s ≠ 0 := Nat.find_spec (some_score μ hh)
  have hr : ‖(‖s‖:ℂ) / s‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr hs)]
  let z : Circle := ⟨_,mem_sphere_zero_iff_norm.mpr hr⟩
  let g := fun x => z * h x
  have hg : Measurable g := measurable_const.mul hh
  have hf : circ μ hg = (z:ℂ) • circ μ hh := rotated hg hh (Eventually.of_forall fun _ => rfl)
  refine ⟨z,j,?_,?_,?_⟩
  · rw [scaled hg hh hf j]
    exact mul_ne_zero z.coe_ne_zero hs
  · intro i hi
    refine Nat.find_min' (some_score μ hh) ?_
    intro he
    exact hi ((scaled hg hh hf i).trans (by rw [he,mul_zero]))
  rw [scaled hg hh hf j,norm_mul,Circle.norm_coe,one_mul]
  exact div_mul_cancel₀ (‖s‖:ℂ) hs

theorem real_anchor (hh : Measurable h) (hg : Measurable g)
    (ha : Anchor μ h) (hb : Anchor μ g) (he : UnitMultiple (circ μ hh) (circ μ hg)) :
    h =ᵐ[μ] g := by
  obtain ⟨z,hz⟩ := he
  obtain ⟨j,hj,hj',hj''⟩ := ha
  obtain ⟨k,hk,hk',hk''⟩ := hb
  have hs := scaled hh hg hz
  have hjk : j = k := by
    refine le_antisymm (hj' k ?_) (hk' j ?_)
    · rw [hs]
      exact mul_ne_zero z.coe_ne_zero hk
    intro h
    exact hj ((hs j).trans (by rw [h,mul_zero]))
  subst k
  have he' : score μ h j = score μ g j := by
    rw [hj'',hs j,norm_mul,Circle.norm_coe,one_mul]
    exact hk''.symm
  have hz' : (z:ℂ) = 1 := mul_right_cancel₀ hk ((hs j).symm.trans (he'.trans (one_mul _).symm))
  apply (raw_circ hh hg).mp
  rw [hz,hz',one_smul]

end Pythagorean.Codes

