import Pythagorean.CrossAlternative

/-!
# Symmetric formulation of exact triples of phase lines
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory ProbabilityTheory Filter Set Components MeasurableSpace
open scoped InnerProductSpace InnerProduct ComplexConjugate ProbabilityTheory

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
  {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
  {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

open Lines ContinuousLinearMap


variable {a : Components.Order} {f g h : X → Circle}

def productAt (a : Components.Order) (f g h : X → Circle) (t : Three X) :=
  f (a.i.view t) * g (a.j.view t) * h (a.k.view t)

def Match (π₀ : Measure (Three X)) (a : Components.Order) (f g h : X → Circle) : Prop :=
  Measurable f ∧ Measurable g ∧ Measurable h ∧ Flat π₀ (productAt a f g h)

theorem Match.exact_first (e : Match π₀ a f g h) : Exact π₀ a f := by
  obtain ⟨hf,hg,hh,z,hz⟩ := e
  refine ⟨fun x => z / g x,hf,measurable_const.div hg,h,hh,?_⟩
  filter_upwards [hz] with t ht
  rw [← ht,productAt,div_eq_iff_eq_mul]
  ac_rfl

theorem Match.turn (e : Match π₀ a f g h) : Match π₀ a.turn g h f := by
  obtain ⟨hf,hg,hh,z,hz⟩ := e
  refine ⟨hg,hh,hf,z,?_⟩
  filter_upwards [hz] with t ht
  rw [← ht]
  simp only [productAt,Components.Order.turn]
  ac_rfl

theorem Match.swap (e : Match π₀ a f g h) : Match π₀ a.swap f h g := by
  obtain ⟨hf,hg,hh,z,hz⟩ := e
  refine ⟨hf,hh,hg,z,?_⟩
  filter_upwards [hz] with t ht
  rw [← ht]
  simp only [productAt,Components.Order.swap]
  ac_rfl

theorem Match.change (p : Pairs π₀ b) (e : Match π₀ a f g h) {F G H : X → Circle}
    (hf : Measurable F) (hg : Measurable G) (hh : Measurable H)
    (he₁ : UnitMultiple (circ (b a.i) hf) (circ (b a.i) e.1))
    (he₂ : UnitMultiple (circ (b a.j) hg) (circ (b a.j) e.2.1))
    (he₃ : UnitMultiple (circ (b a.k) hh) (circ (b a.k) e.2.2.1)) :
    Match π₀ a F G H := by
  obtain ⟨u,hu⟩ := (multiple_iff hf e.1).mp he₁
  obtain ⟨v,hv⟩ := (multiple_iff hg e.2.1).mp he₂
  obtain ⟨w,hw⟩ := (multiple_iff hh e.2.2.1).mp he₃
  obtain ⟨z,hz⟩ := e.2.2.2
  refine ⟨hf,hg,hh,u*v*w*z,?_⟩
  filter_upwards [hz,(p.marginal a.i).quasiMeasurePreserving.ae hu,
    (p.marginal a.j).quasiMeasurePreserving.ae hv,(p.marginal a.k).quasiMeasurePreserving.ae hw]
    with t ht h₁ h₂ h₃
  rw [← ht,productAt,productAt,div_eq_iff_eq_mul.mp h₁,div_eq_iff_eq_mul.mp h₂,
    div_eq_iff_eq_mul.mp h₃]
  ac_rfl

theorem exact_match (e : Exact π₀ a f) : ∃ g h, Match π₀ a f g h := by
  obtain ⟨χ,hf,hχ,θ,hθ,he⟩ := e
  refine ⟨fun x => (χ x)⁻¹,θ,hf,hχ.inv,hθ,1,?_⟩
  filter_upwards [he] with t ht
  rw [productAt,ht,mul_right_comm,mul_inv_cancel]

end Pythagorean.Cross

