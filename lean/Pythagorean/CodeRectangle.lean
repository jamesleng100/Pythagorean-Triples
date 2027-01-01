import Pythagorean.CodeFill

/-!
# Reading a generator by conditional probabilities of rectangles
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace Filter Set Components Cross ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X : Type} [m : MeasurableSpace X] [StandardBorelSpace X]
variable {π₀ : Measure (Three X)} [IsProbabilityMeasure π₀]
    {b : Position → Measure X} [∀ i, IsProbabilityMeasure (b i)]

def rect (a : Components.Order) (j : ProbeIndex X) : Set (Three X) :=
  a.k.view ⁻¹' j.1.val ∩ a.j.view ⁻¹' j.2.val

theorem rect_meas (a : Components.Order) (j : ProbeIndex X) : MeasurableSet (rect a j) :=
  ((view_meas a.k) (sample_meas j.1.property)).inter ((view_meas a.j) (sample_meas j.2.property))

theorem rectangle_average (p : Pairs π₀ b) (a : Components.Order) (j : ProbeIndex X)
    {S : Set X} (hs : MeasurableSet S) :
    ⟪event (b a.i) hs,generators p a j⟫_ℂ =
      (π₀.real (a.i.view ⁻¹' S ∩ rect a j) : ℂ) := by
  let R : Events X := ⟨j.1.val,sample_meas j.1.property⟩
  let T : Events X := ⟨j.2.val,sample_meas j.2.property⟩
  refine ((expansion p a.outside.swap).mean R (event (b a.i) hs) (test (b a.j) j.2)).trans ?_
  refine (cut_pair p a.outside.swap (event (b a.i) hs) R T).trans ?_
  change (∫ t in rect a j, conj (event (b a.i) hs (a.i.view t)) ∂π₀) = _
  have he : (fun t => conj (event (b a.i) hs (a.i.view t))) =ᵐ[π₀]
      (a.i.view ⁻¹' S).indicator (fun _ => (1:ℂ)) := by
    filter_upwards [(p.marginal a.i).quasiMeasurePreserving.ae (event_apply hs)] with t ht
    by_cases h : a.i.view t ∈ S <;> simp [h,ht]
  rw [integral_congr_ae (ae_restrict_of_ae he),setIntegral_indicator ((view_meas a.i) hs),
    inter_comm,setIntegral_const,Complex.real_smul,mul_one]

theorem generators_read (p : Pairs π₀ b) (a : Components.Order) (j : ProbeIndex X)
    {f : X → ℂ} (hf : MemLp f 2 (b a.i))
    (he : ∀ S, MeasurableSet S → (∫ x in S, f x ∂b a.i) =
      (π₀.real (a.i.view ⁻¹' S ∩ rect a j):ℂ)) :
    ⇑(generators p a j) =ᵐ[b a.i] f := by
  suffices h : generators p a j = hf.toLp f by rw [h]; exact hf.coeFn_toLp
  apply detect
  intro R
  rw [rectangle_average p a j R.property,event_integral,← he R.val R.property]
  exact integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp.symm)

end Pythagorean.Codes

