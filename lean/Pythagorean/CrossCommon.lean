import Pythagorean.CrossDraw
import Pythagorean.LinePhase

/-!
# An agreement between two directions is a function of the common cell

The two ratios of phases agree under a conditional product measure.
Their common value is given by a measurable phase of the single cell.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory Filter Set Lines
open scoped ProbabilityTheory

section Scalar

variable {X Y Z : Type} [m : MeasurableSpace X] [k : MeasurableSpace Y] [n : MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {ρ : Measure Z} [IsProbabilityMeasure ρ] {π : X → Y} {σ : X → Z}

theorem const_equal (hp : MeasurePreserving (fun x => (π x,σ x)) μ (ν.prod ρ))
    {f : Y → Circle} {g : Z → Circle} (h : ∀ᵐ x ∂μ, f (π x) = g (σ x)) :
    ∃ z, ∀ᵐ x ∂μ, f (π x) = z := by
  have he : ∀ᵐ p ∂ν.prod ρ, f p.1 = g p.2 := transfer_ae hp h
  obtain ⟨y,hy⟩ := (Measure.ae_ae_of_ae_prod he).exists
  have hs : MeasurePreserving σ μ ρ := measurePreserving_snd.comp hp
  refine ⟨f y,?_⟩
  filter_upwards [h,hs.quasiMeasurePreserving.ae hy] with t ht ht'
  exact ht.trans ht'.symm

theorem constant_factor (hπ : Measurable π) {f : X → Circle} (hf : Measurable f)
    (h : ∀ᵐ x ∂μ, ∃ z, ∀ᵐ y ∂conditional μ hπ.comap_le x, f y = z) :
    ∃ g : Y → Circle, Measurable g ∧ ∀ᵐ x ∂μ, f x = g (π x) := by
  let K := conditional μ hπ.comap_le
  let v (x) := ∫ y, (f y:ℂ) ∂K x
  have hm := (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtype_val).measurable.comp hf
  have hv : Measurable[k.comap π,inferInstance] v := by
    simp only [v,K,value]
    exact hm.stronglyMeasurable.integral_condExpKernel.measurable
  obtain ⟨w,hw,he⟩ := hv.exists_eq_measurable_comp
  let g := fun y => Circle.exp (w y).arg
  have hg : Measurable g := Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp hw)
  refine ⟨g,hg,?_⟩
  have h₁ : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, π y = π x :=
    known hπ.comap_le (Measurable.of_comap_le le_rfl)
  have h₂ : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, f y = g (π y) := by
    filter_upwards [h,h₁] with x hx hπ'
    obtain ⟨z,hz⟩ := hx
    have hx' : w (π x) = (z:ℂ) := by
      refine (congrFun he x).symm.trans ?_
      have ha : (fun y => (f y:ℂ)) =ᵐ[K x] fun _ => (z:ℂ) :=
        hz.mono fun _ hh => congrArg (fun c : Circle => (c:ℂ)) hh
      exact (integral_congr_ae ha).trans (by rw [integral_const,probReal_univ,one_smul])
    filter_upwards [hz,hπ'] with y hy hy'
    simp only [hy,hy',g,hx',Circle.exp_arg]
  have ht : ∀ᵐ x ∂K ∘ₘ μ, f x = g (π x) :=
    Measure.ae_comp_of_ae_ae (measurableSet_eq_fun hf (hg.comp hπ)) h₂
  rwa [show K ∘ₘ μ = μ from stationary hπ.comap_le] at ht

end Scalar

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

namespace Crossing

variable [StandardBorelSpace X] (s : Crossing μ r c u)
include s

theorem common_centre (i k : Position) {f g : Three X → Circle} (hf : Measurable f)
    (he : ∀ᵐ t ∂μ, f (k.view t) = g (row i t)) :
    ∃ h : X → Circle, Measurable h ∧
      (∀ᵐ w ∂c k, f w = h (i.view w)) ∧ ∀ᵐ w ∂r i, g w = h (k.view w) := by
  have h₁ : ∀ᵐ t ∂μ, ∃ z, ∀ᵐ y ∂conditional μ (common_le i k) t, f (k.view y) = z := by
    filter_upwards [s.independent_at_cell i k,passes (common_le i k) he] with t ht he'
    exact const_equal ht he'
  obtain ⟨h,hh,h₂⟩ := constant_factor (entry_meas i k) (hf.comp (view_meas k)) h₁
  refine ⟨h,hh,transfer_ae (s.col_mp k) h₂,transfer_ae (s.row_mp i) ?_⟩
  filter_upwards [he,h₂] with t ht ht'
  rw [cell]
  exact ht.symm.trans ht'

end Crossing
end Pythagorean.Components

