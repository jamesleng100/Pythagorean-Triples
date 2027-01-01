import Pythagorean.CodeLower
import Pythagorean.CrossSquare
import Pythagorean.CrossLift

/-!
# Drawing a triple conditional on the base of a prescribed coordinate
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory ProbabilityTheory Filter Components MeasurableSpace
open scoped ProbabilityTheory

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
    (hu : U ≤ m) {ν : Measure (Three X)} [IsProbabilityMeasure ν]
    {μ : Measure X} {i : Position}

abbrev observed (hu : U ≤ m) (i : Position) :
    U.comap (i.view (X := X)) ≤ Prod.instMeasurableSpace :=
  (MeasurableSpace.comap_mono hu).trans (axis_le i)

def diag (x : X) : Three X := (x,x,x)

theorem diag_meas : Measurable (diag (X := X)) :=
  measurable_id.prodMk (measurable_id.prodMk measurable_id)

abbrev slotLaw (hu : U ≤ m) (ν : Measure (Three X)) [IsProbabilityMeasure ν] (i : Position) :=
  (conditional ν (observed hu i)).comap diag diag_meas

theorem slot_at (ν : Measure (Three X)) [IsProbabilityMeasure ν] (i : Position) (t : Three X) :
    slotLaw hu ν i (i.view t) = conditional ν (observed hu i) t := by
  apply Components.ext
  intro S hS
  have hm : Measurable[axis X i,inferInstance]
      (fun y => (conditional ν (observed hu i) y).real S) :=
    (mass_meas (μ := ν) (observed hu i) (sample_meas hS)).mono
      (MeasurableSpace.comap_mono hu) le_rfl
  obtain ⟨f,_,hf⟩ := hm.exists_eq_measurable_comp
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hh (y : Three X) : (conditional ν (observed hu i) y).real S = f (i.view y) := congrFun hf y
  change (conditional ν (observed hu i) (diag (i.view t))).real S =
    (conditional ν (observed hu i) t).real S
  rw [hh,hh]
  cases i <;> rfl

theorem slot_mass (ν : Measure (Three X)) [IsProbabilityMeasure ν] (i : Position)
    {S : Set (Three X)} (hs : MeasurableSet S) :
    Measurable[U,inferInstance] (fun x => (slotLaw hu ν i x).real S) := by
  have he : i.view ∘ (diag (X := X)) = id := by cases i <;> rfl
  have h : Measurable[U,U.comap (i.view (X := X))] diag :=
    Measurable.of_comap_le (by rw [comap_comp,he,MeasurableSpace.comap_id])
  exact (mass_meas (μ := ν) (observed hu i) hs).comp h

theorem draw (hi : MeasurePreserving i.view ν μ) {p : Three X → Prop} (h : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂slotLaw hu ν i x, p y := by
  refine transfer_ae hi ?_
  filter_upwards [passes (observed hu i) h] with t ht
  rw [slot_at]
  exact ht

theorem reassemble (hi : MeasurePreserving i.view ν μ) {p : Three X → Prop}
    (hm : MeasurableSet {y | p y}) (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂slotLaw hu ν i x, p y) : ∀ᵐ y ∂ν, p y := by
  have he : ∀ᵐ t ∂ν, ∀ᵐ y ∂conditional ν (observed hu i) t, p y := by
    filter_upwards [hi.quasiMeasurePreserving.ae h] with t ht
    rwa [slot_at] at ht
  have ht := Measure.ae_comp_of_ae_ae hm he
  rwa [stationary] at ht

theorem slot_same (hi : MeasurePreserving i.view ν μ) {Z : Type}
    [MeasurableSpace Z] [StandardBorelSpace Z]
    {K : X → Measure Z} [∀ x, IsProbabilityMeasure (K x)]
    (hk : ∀ S ∈ samples Z, Measurable[U,inferInstance] (fun x => (K x).real S)) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂slotLaw hu ν i x, K (i.view t) = K x := by
  refine transfer_ae hi ?_
  have he : ∀ᵐ t ∂ν, ∀ᵐ y ∂conditional ν (observed hu i) t, K (i.view y) = K (i.view t) :=
    known_law (observed hu i) (ν := fun t => K (i.view t))
      (fun _ hs => (hk _ hs).comp (Measurable.of_comap_le le_rfl))
  filter_upwards [he] with t ht
  rw [slot_at]
  exact ht

end Pythagorean.Codes

