import Pythagorean.CrossLink

/-!
# Conditional means in an exact relation

Fixing the third variable preserves both of the other marginals.
If the first mean is nonzero, the third variable is then constant
and the other two are constant by pairwise independence.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap


def phaseMean (μ : Measure X) (h : X → Circle) : ℂ := ∫ x, (h x:ℂ) ∂μ

theorem phaseMean_map {Y : Type} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {f : Y → X} (hp : MeasurePreserving f ν μ) {h : X → Circle} (hh : Measurable h) :
    phaseMean μ h = ∫ y, (h (f y):ℂ) ∂ν := by
  have hm := (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).measurable.comp hh
  rw [phaseMean,← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable

theorem relation_mean (p : Pairs π₀ b) (a : Components.Order)
    {h χ θ : X → Circle} (hh : Measurable h) (hχ : Measurable χ)
    (he : ∀ᵐ t ∂π₀, χ (a.j.view t) = h (a.i.view t) * θ (a.k.view t)) :
    ∀ᵐ t ∂π₀, phaseMean (b a.j) χ = phaseMean (b a.i) h * (θ (a.k.view t):ℂ) := by
  have hk : ∀ᵐ t ∂π₀, ∀ᵐ y ∂conditional π₀ (axis_le a.k) t, a.k.view y = a.k.view t :=
    known (axis_le a.k) (Measurable.of_comap_le le_rfl)
  filter_upwards [independent_conditional (p a.i a.k a.ik),independent_conditional (p a.j a.k a.jk),
    hk,passes (axis_le a.k) he] with t hi hj hk' he'
  rw [phaseMean_map hj hχ,phaseMean_map hi hh,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [he',hk'] with y hy hy'
  rw [hy,hy',Circle.coe_mul]

def Flat (μ : Measure X) (h : X → Circle) := ∃ z, ∀ᵐ x ∂μ, h x = z

theorem flat_of_average (p : Pairs π₀ b) (a : Components.Order)
    {h χ : X → Circle} (he : RelationAt π₀ a h χ) (hn : phaseMean (b a.i) h ≠ 0) :
    Flat (b a.i) h := by
  obtain ⟨θ,_,hθ⟩ := he.2.2
  have hh := relation_mean p a he.1 he.2.1 hθ
  obtain ⟨y,hy⟩ := hh.exists
  have ht : ∀ᵐ t ∂π₀, h (a.i.view t) = χ (a.j.view t) / θ (a.k.view y) := by
    filter_upwards [hh,hθ] with t h₁ h₂
    have hc : θ (a.k.view t) = θ (a.k.view y) := Subtype.ext (mul_left_cancel₀ hn (h₁.symm.trans hy))
    rw [h₂,hc,mul_div_cancel_right]
  obtain ⟨z,hz⟩ := const_equal (f := h) (g := fun x => χ x / θ (a.k.view y))
    (p a.i a.j a.ij) ht
  exact ⟨z,transfer_ae (p.marginal a.i) hz⟩

end Pythagorean.Cross

