import Pythagorean.CrossExactMean

/-!
# Orthogonality of different exact lines
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap

variable {a : Components.Order} {h g : X → Circle}

theorem Exact.meas (e : Exact π₀ a h) : Measurable h := by
  obtain ⟨_,hh⟩ := e
  exact hh.1

theorem Exact.divide (e : Exact π₀ a h) (f : Exact π₀ a g) : Exact π₀ a (fun x => h x / g x) := by
  obtain ⟨χ,hh,hχ,θ,hθ,h₁⟩ := e
  obtain ⟨ψ,hg,hψ,τ,hτ,h₂⟩ := f
  refine ⟨fun x => χ x / ψ x,hh.div hg,hχ.div hψ,fun x => θ x / τ x,hθ.div hτ,?_⟩
  filter_upwards [h₁,h₂] with t ht hu
  rw [ht,hu,mul_div_mul_comm]

variable {μ : Measure X} [IsProbabilityMeasure μ]

theorem circ_inner (hh : Measurable h) (hg : Measurable g) :
    ⟪circ μ hg,circ μ hh⟫_ℂ = phaseMean μ (fun x => h x / g x) := by
  rw [L2.inner_def,phaseMean]
  apply integral_congr_ae
  filter_upwards [circ_apply (μ := μ) hh,circ_apply (μ := μ) hg] with x hx hy
  rw [hx,hy,RCLike.inner_apply',div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,mul_comm]
  rfl

theorem multiple_iff (hh : Measurable h) (hg : Measurable g) :
    UnitMultiple (circ μ hh) (circ μ hg) ↔ Flat μ (fun x => h x / g x) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    have hz := circ_apply (μ := μ) hh
    rw [ha] at hz
    filter_upwards [hz,Lp.coeFn_smul (a:ℂ) (circ μ hg),circ_apply (μ := μ) hg] with x hx hy hz'
    apply div_eq_iff_eq_mul.mpr
    apply Subtype.ext
    rw [Circle.coe_mul,← hx,hy,Pi.smul_apply,hz',smul_eq_mul]
  rintro ⟨a,ha⟩
  refine ⟨a,Lp.ext ?_⟩
  filter_upwards [ha,circ_apply (μ := μ) hh,Lp.coeFn_smul (a:ℂ) (circ μ hg),
    circ_apply (μ := μ) hg] with x hx hy hz ht
  rw [hy,hz,Pi.smul_apply,ht,smul_eq_mul,div_eq_iff_eq_mul.mp hx,Circle.coe_mul]

theorem exact_dichotomy (p : Pairs π₀ b) (e : Exact π₀ a h) (f : Exact π₀ a g) :
    UnitMultiple (circ (b a.i) e.meas) (circ (b a.i) f.meas) ∨
      ⟪circ (b a.i) e.meas,circ (b a.i) f.meas⟫_ℂ = 0 := by
  by_cases hz : phaseMean (b a.i) (fun x => h x / g x) = 0
  · right
    exact inner_eq_zero_symm.mp ((circ_inner e.meas f.meas).trans hz)
  left
  obtain ⟨_,he⟩ := e.divide f
  exact (multiple_iff e.meas f.meas).mpr (flat_of_average p a he hz)

end Pythagorean.Cross

