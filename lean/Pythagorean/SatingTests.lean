import Pythagorean.Detection
import Pythagorean.SatingFields
import Pythagorean.SquareStability

/-!
# Reduction from individual phase witnesses to countably many tests

The event vectors from all visible phases form a separable subspace
in the topological sense. It is enough to retain a dense sequence
of those vectors and one witness phase for each.
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory MeasurableSpace Set Filter Spectrum TopologicalSpace RelativeSquare
open scoped InnerProductSpace

variable {Y G ι : Type} {U : MeasurableSpace Y} [m : MeasurableSpace Y]
  {μ : Measure Y} [IsProbabilityMeasure μ] {T : Action μ} {u : ι → Weights}
  {P : Ultrafilter ι} [CommGroup G] [b : MeasurableSpace G]

def SingleTest (T : Action μ) (u : ι → Weights) (P : Ultrafilter ι)
    (G : Type) [CommGroup G] [MeasurableSpace G] (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace Y := m
  ∀ f : Y → ℝ, Integrable f μ → Centered μ U f → (∀ᵐ y ∂μ, |f y| ≤ 1) →
    Survives T u P f → ∃ φ : Y → G, Visible T φ U ∧ ¬ Centered μ (onePhase U φ) f

def witnesses (T : Action μ) (U : MeasurableSpace Y)
    (G : Type) [CommGroup G] [MeasurableSpace G] : Set (Lp ℝ 2 μ) :=
  letI : MeasurableSpace Y := m
  {v | ∃ φ : Y → G, Visible T φ U ∧ ∃ A : Set Y, MeasurableSet[onePhase U φ] A ∧
    ∃ h : MeasurableSet A, event μ h = v}

theorem one_test {f : Y → ℝ} (hu : U ≤ m) (ht : SingleTest T u P G U)
    (hf : Integrable f μ) (hz : Centered μ U f) (hb : ∀ᵐ y ∂μ, |f y| ≤ 1)
    (hs : Survives T u P f) {v : Lp ℝ 2 μ} (hv : ⇑v =ᵐ[μ] f) :
    ∃ z ∈ witnesses T U G, ⟪z,v⟫_ℝ ≠ 0 := by
  obtain ⟨φ,hφ,hn⟩ := ht f hf hz hb hs
  have hm : onePhase U φ ≤ m := sup_le hu hφ.measurable.comap_le
  by_contra! h
  refine hn fun A ha => ?_
  have ht' := h (event μ (hm A ha)) ⟨φ,hφ,A,ha,hm A ha,rfl⟩
  rw [event_integral] at ht'
  exact (integral_congr_ae (ae_restrict_of_ae hv.symm)).trans ht'

theorem test_sequence [StandardBorelSpace Y] (hu : U ≤ m) (ht : SingleTest T u P G U) :
    ∃ F : ℕ → Y → G, Detects T u P F U := by
  let H := witnesses T U G
  have hH : H.Nonempty :=
    ⟨event μ MeasurableSet.univ,(fun _ => (1 : G)),Visible.one T U,univ,
      MeasurableSet.univ,MeasurableSet.univ,rfl⟩
  letI : Nonempty H := hH.to_subtype
  let s := denseSeq H
  have hseq (i : ℕ) : ∃ φ : Y → G, Visible T φ U ∧ ∃ A : Set Y, MeasurableSet[onePhase U φ] A ∧
      ∃ h : MeasurableSet A, event μ h = (s i).val := (s i).property
  choose F hF using hseq
  refine ⟨F,?_⟩
  intro f hf hz hb hs
  obtain ⟨a,ha⟩ := bounded_rep hf ⟨1,hb⟩
  obtain ⟨z,hz',hn⟩ := one_test hu ht hf hz hb hs ha
  by_contra! hall
  have hc : IsClosed {x : H | ⟪x.val,a.v⟫_ℝ = 0} :=
    isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const
  have hd : range s ⊆ {x : H | ⟪x.val,a.v⟫_ℝ = 0} := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨hv,A,hA,hm,he⟩ := hF i
    change ⟪(s i).val,a.v⟫_ℝ = 0
    rw [← he,event_integral]
    exact (integral_congr_ae (ae_restrict_of_ae ha)).trans (hall i hv A hA)
  exact hn (closure_minimal hd hc (denseRange_denseSeq H ⟨z,hz'⟩))

end Pythagorean.Sating

