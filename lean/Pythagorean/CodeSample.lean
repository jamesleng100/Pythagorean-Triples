import Pythagorean.CodeMeet
import Pythagorean.CodeReverse

/-!
# Passing measurable consequences of crossings to two independent draws

Reverse the order inside each ergodic component. The inner law
then comes from the original joining and no longer varies with the
component. Stationarity of the component kernel finishes the averaging.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal ProbabilityTheory

variable {A : System} {P : Ultrafilter Five}

abbrev drawLaw (A : System) (P : Ultrafilter Five) (i : Position) :=
  slotLaw A.closed.1 (A.triple P).law i

theorem crossing_test (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (i k : Position) {R : Three A.X → Three A.X → Prop}
    (hm : MeasurableSet {t : Three A.X × Three A.X | R t.1 t.2})
    (he : ∀ᵐ y ∂(A.triple P).law, ∀ z, Meet A P i k y z → R y z) :
    ∀ᵐ x ∂A.μ, ∀ᵐ y ∂drawLaw A P k x, ∀ᵐ z ∂drawLaw A P i x, R y z := by
  have hs' : MeasurableSet {z | ∀ᵐ y ∂drawLaw A P k (i.view z), R y z} :=
    ae_meas (ν := fun z => drawLaw A P k (i.view z))
      ((drawLaw A P k).measurable.comp (view_meas i)) (p := fun z y => R y z) (measurable_swap hm)
  have h₁ : ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d,
      ∀ᵐ y ∂drawLaw A P k (i.view z), R y z := by
    filter_upwards [in_component hs hp hc i k,good_components A hs hp] with d hd hd'
    refine reverse_draws (k.marginal (A.triple P)) (hd'.marginal i) hm ?_
    filter_upwards [hd,he] with y hy hy'
    exact hy.mono (hy' : ∀ z, Meet A P i k y z → R y z)
  have h₂ : ∀ᵐ z ∂(A.triple P).law, ∀ᵐ y ∂drawLaw A P k (i.view z), R y z := by
    have h := Measure.ae_comp_of_ae_ae (κ := column A P) hs' h₁
    rwa [show column A P ∘ₘ (A.triple P).law = (A.triple P).law from
      stationary (invariants_le (Components.action A P))] at h
  filter_upwards [independent_draws (i.marginal (A.triple P)) h₂] with x hx
  exact (Measure.ae_ae_comm hm).mpr hx

end Pythagorean.Codes

