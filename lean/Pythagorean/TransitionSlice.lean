import Pythagorean.CountingPartner
import Pythagorean.CountingIntegral

/-!
# A finite graph in the coupling over a prescribed input label
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


def input (i : Position) (y : Three A.X) : Ground A := ⟨i.view y⟩

theorem input_base (i : Position) :
    Measurable[A.U.comap i.view,inferInstance] (input (A := A) i) :=
  Ground.wrap_base.comp (Measurable.of_comap_le le_rfl)

def source (i : Position) (n : ℕ) (y : Three A.X) : Name := k.ground.read n (input i y)

def fillGraph (i : Position) (n : ℕ) (y : Three A.X) := k.complete i y (k.source i n y)

def sheet (i : Position) (n : ℕ) := input i ⁻¹' k.ground.domain n

def testSet (n : ℕ) (S : Set (Ground A)) := k.ground.front n ∩ Prod.fst ⁻¹' S

theorem sheet_known (i : Position) (n : ℕ) :
    MeasurableSet[A.U.comap i.view] (k.sheet i n) :=
  input_base i (k.ground.domain_meas n)

theorem test_meas (n : ℕ) {S : Set (Ground A)} (hS : MeasurableSet S) :
    MeasurableSet (k.testSet n S) :=
  (k.ground.front_meas n).inter (measurable_fst hS)

theorem test_finite (n : ℕ) (S : Set (Ground A)) : k.ζ (k.testSet n S) ≠ ∞ := by
  refine ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt ?_)
  rw [Enumeration.front_mass]
  exact measure_lt_top _ _

variable {k} {ρ : Measure (Three A.X)} (h : k.CompatibleLaw ρ)

include h

theorem CompatibleLaw.section_finite (i : Position) (n : ℕ) {S : Set (Ground A)}
    (hS : MeasurableSet S) :
    k.tuples.lift ρ (project i ⁻¹' k.testSet n S) ≠ ∞ := by
  rw [(h.preserves i).measure_preimage (k.test_meas n hS).nullMeasurableSet]
  exact k.test_finite _ _

theorem CompatibleLaw.slice_projection (i : Position) (n : ℕ) {S : Set (Ground A)}
    (hS : MeasurableSet S) :
    MeasurePreserving (fun y => (y,k.fillGraph i n y))
      (ρ.restrict (k.sheet i n ∩ input i ⁻¹' S))
      ((k.tuples.lift ρ).restrict (project i ⁻¹' k.testSet n S)) := by
  have hm : Measurable (input (A := A) i) := (input_base i).mono (observed A.closed.1 i) le_rfl
  have hg : Measurable (k.fillGraph i n) :=
    k.completion i measurable_id ((k.ground.meas n).comp hm)
  have hu := (hm (k.ground.domain_meas n)).inter (hm hS)
  have he : ∀ᵐ y ∂ρ, y ∈ k.sheet i n ∩ input i ⁻¹' S → k.matched y (k.fillGraph i n y) := by
    filter_upwards [h.regular] with y hy ht
    exact (hy.chosen (i := i) (c := k.source i n y) ht.1.1.1).1
  have hs := Enumeration.slice_preserving hu hg (h.regular.mono fun _ hy => hy.complete) he
  have ht : project i ⁻¹' k.testSet n S =ᵐ[k.tuples.lift ρ]
      Enumeration.slice (k.sheet i n ∩ input i ⁻¹' S) (k.fillGraph i n) := by
    have h₁ := (h.preserves i).measurable (k.test_meas n hS)
    have h₂ := Enumeration.slice_meas hu hg
    refine k.tuples.ae_lift ?_ ?_
    · simp only [eq_iff_iff,iff_iff_implies_and_implies]
      exact (imp_meas h₁ h₂).inter (imp_meas h₂ h₁)
    filter_upwards [h.regular] with y hy t ht
    apply propext
    constructor
    · rintro ⟨⟨hd,hc⟩,hb⟩
      refine ⟨⟨hd,hb⟩,?_⟩
      change k.source i n y = i.view t at hc
      rw [fillGraph,hc,hy.returns ht]
    rintro ⟨⟨hd,hb⟩,hval⟩
    change k.fillGraph i n y = t at hval
    subst t
    exact ⟨⟨hd,(hy.chosen (i := i) (c := k.source i n y) hd.1.1).2.symm⟩,hb⟩
  rwa [Measure.restrict_congr_set ht]

end Kind
end Pythagorean.Codes

