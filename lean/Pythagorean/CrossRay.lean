import Pythagorean.CrossPoint
import Pythagorean.LinePhase

/-!
# Recovering a measurable phase from scalar operator coefficients
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X : Type} [MeasurableSpace X]
  {μ ν κ ρ : Measure X} {F : X → B →L[ℂ] A} {G : X → H →L[ℂ] E}
  {K : X → E →L[ℂ] A} {N : X → H →L[ℂ] B}

open Lines Metric
open scoped ComplexConjugate

def UnitMultiple (u v : B) : Prop := ∃ a : Circle, u = (a:ℂ) • v

theorem UnitMultiple.symm {u v : B} (h : UnitMultiple u v) : UnitMultiple v u := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a⁻¹,by rw [smul_smul,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,one_smul]⟩

theorem UnitMultiple.trans {u v w : B} (h : UnitMultiple u v) (g : UnitMultiple v w) :
    UnitMultiple u w := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a*b,by rw [smul_smul,Circle.coe_mul]⟩

theorem unit_proportional {u v : B} {a b : Circle}
    (h : (a:ℂ) • u = (b:ℂ) • v) : UnitMultiple u v := by
  refine ⟨a⁻¹ * b,?_⟩
  rw [Circle.coe_mul,← smul_smul,← h,smul_smul,← Circle.coe_mul,inv_mul_cancel,
    Circle.coe_one,one_smul]

theorem Expansion.ray (a : Expansion μ F) {u : A} {w : B} (hw : w ≠ 0)
    (h : ∀ᵐ i ∂μ, UnitMultiple (((F i)†) u) w) :
    ∃ χ : X → Circle, Measurable χ ∧ ∀ᵐ i ∂μ, ((F i)†) u = (χ i:ℂ) • w := by
  let q := (a.integrable u w).aestronglyMeasurable
  let g := q.mk (fun i => ⟪u,F i w⟫_ℂ)
  have hg : Measurable g := q.stronglyMeasurable_mk.measurable
  let r := fun i => conj (g i) / ⟪w,w⟫_ℂ
  have hr : Measurable r := by unfold r; fun_prop
  refine ⟨fun i => Circle.exp (r i).arg,Circle.exp.continuous.measurable.comp
    (Complex.measurable_arg.comp hr),?_⟩
  filter_upwards [h,q.ae_eq_mk] with i hi he
  obtain ⟨b,hb⟩ := hi
  have hd : r i = (b:ℂ) := by
    change conj (g i) / _ = _
    rw [← show ⟪u,F i w⟫_ℂ = g i from he,← adjoint_inner_left,inner_conj_symm,hb,
      inner_smul_right,mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hw)]
  rw [hd,Circle.exp_arg]
  exact hb

theorem Expansion.eigenphase [SecondCountableTopology A] [SecondCountableTopology B]
    [IsProbabilityMeasure μ] (a : Expansion μ F) (h : FixedSquare μ F)
    (h' : FixedSquare μ (rev F)) {u : A} (hn : u ≠ 0) (hu : Common a.operators u) :
    ∃ (w : B) (χ : X → Circle), w ≠ 0 ∧ Measurable χ ∧
      ∀ᵐ i ∂μ, ((F i)†) u = (χ i:ℂ) • w := by
  obtain ⟨w,hw,he⟩ := a.line h h' hn hu
  have hh : ∀ᵐ i ∂μ, UnitMultiple (((F i)†) u) w := by
    filter_upwards [he] with i hi
    obtain ⟨z,hz,hz'⟩ := hi
    exact ⟨⟨z,mem_sphere_zero_iff_norm.mpr hz⟩,hz'⟩
  obtain ⟨χ,hχ,hc⟩ := a.ray hw hh
  exact ⟨w,χ,hw,hχ,hc⟩

end Pythagorean.Cross

