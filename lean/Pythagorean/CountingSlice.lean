import Pythagorean.CountingMap
import Pythagorean.CountingSigma

/-!
# Restriction of a counting lift to a single partial section
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

namespace Enumeration

variable {b : Enumeration X I} {μ : Measure X} {S : Set X} {g : X → I}

def slice (S : Set X) (g : X → I) := {p : X × I | p.1 ∈ S ∧ g p.1 = p.2}

theorem slice_meas (hS : MeasurableSet S) (hg : Measurable g) : MeasurableSet (slice S g) :=
  (measurable_fst hS).inter (measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd)

theorem slice_sum {x : X} (hx : b.Full x) (he : x ∈ S → b.keep x (g x))
    (T : Set (X × I)) :
    b.fibreSum ((T ∩ slice S g).indicator 1) x =
      (S.indicator (fun v => T.indicator (1 : X × I → ℝ≥0∞) (v,g v))) x := by
  rw [over_eq hx]
  by_cases h : x ∈ S
  · let i : {i // b.keep x i} := ⟨g x,he h⟩
    rw [tsum_eq_single i,indicator_of_mem h]
    · by_cases ht : (x,g x) ∈ T <;> simp [slice,i,h,ht]
    intro j hj
    apply indicator_of_notMem
    intro hm
    exact hj (Subtype.ext hm.2.2.symm)
  rw [indicator_of_notMem h]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  exact indicator_of_notMem (fun ht => h ht.2.1) _

theorem slice_preserving (hS : MeasurableSet S) (hg : Measurable g)
    (hh : ∀ᵐ x ∂μ, b.Full x) (he : ∀ᵐ x ∂μ, x ∈ S → b.keep x (g x)) :
    MeasurePreserving (fun x => (x,g x)) (μ.restrict S) ((b.lift μ).restrict (slice S g)) := by
  have hu : Measurable (fun x => (x,g x)) := measurable_id.prodMk hg
  refine ⟨hu,Measure.ext fun T hT => ?_⟩
  have hm := hT.inter (slice_meas hS hg)
  rw [Measure.restrict_apply hT,← lintegral_indicator_one hm,
    b.lintegral_lift (measurable_one.indicator hm),← lintegral_indicator_one hT,
    lintegral_map (measurable_one.indicator hT) hu,← lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [hh,he] with x hx ht
  exact (slice_sum hx ht T).symm

theorem front_preserving (b : Enumeration X I) (hh : ∀ᵐ x ∂μ, b.Full x) (n : ℕ) :
    MeasurePreserving (b.graph n) (μ.restrict (b.domain n)) ((b.lift μ).restrict (b.front n)) :=
  slice_preserving (b.domain_meas n) (b.meas n) hh (Eventually.of_forall fun _ h => h.1)

end Enumeration
end Pythagorean

