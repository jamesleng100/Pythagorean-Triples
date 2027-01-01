import Pythagorean.LawBoxes

/-!
# Increasing sigma-algebras modulo null sets

On the ambient product of a tower the projections commute almost
surely. The coordinate fields need only increase modulo null sets.
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory Filter Set MeasurableSpace

variable {X : Type} [m : MeasurableSpace X] {μ ν : Measure X} {W : ℕ → MeasurableSpace X}

structure Layers (μ : Measure X) (W : ℕ → MeasurableSpace X) : Prop where
  le : ∀ n, W n ≤ m
  step : ∀ n E, MeasurableSet[W n] E → ∃ B, MeasurableSet[W (n+1)] B ∧ E =ᵐ[μ] B

namespace Layers

def pieces (μ : Measure X) (W : ℕ → MeasurableSpace X) : Set (Set X) :=
  {E | MeasurableSet E ∧ ∃ n B, MeasurableSet[W n] B ∧ E =ᵐ[μ] B}

theorem lift_event (h : Layers μ W) {i j : ℕ} (hij : i ≤ j) {E : Set X}
    (he : MeasurableSet[W i] E) : ∃ B, MeasurableSet[W j] B ∧ E =ᵐ[μ] B := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨E,he,EventuallyEq.rfl⟩
  | succ j _ ih =>
    obtain ⟨B,hb,h₁⟩ := ih
    obtain ⟨C,hc,h₂⟩ := h.step j B hb
    exact ⟨C,hc,h₁.trans h₂⟩

theorem pi (h : Layers μ W) : IsPiSystem (pieces μ W) := by
  rintro E ⟨he,i,A,ha,h₁⟩ F ⟨hf,j,B,hb,h₂⟩ _
  obtain ⟨C,hc,h₃⟩ := h.lift_event (le_max_left i j) ha
  obtain ⟨D,hd,h₄⟩ := h.lift_event (le_max_right i j) hb
  refine ⟨he.inter hf,_,_,hc.inter hd,?_⟩
  filter_upwards [h₁.trans h₃,h₂.trans h₄] with x hx hy
  change (x ∈ E ∧ x ∈ F) = (x ∈ C ∧ x ∈ D)
  exact congrArg₂ And hx hy

theorem lower (h : Layers μ W) : (⨆ n, W n) ≤ generateFrom (pieces μ W) := by
  refine iSup_le fun n E he => ?_
  exact measurableSet_generateFrom ⟨h.le _ _ he,n,E,he,EventuallyEq.rfl⟩

theorem upper : generateFrom (pieces μ W) ≤ m := generateFrom_le (fun _ h => h.1)

theorem centered (h : Layers μ W) {f : X → ℝ} (hf : Integrable f μ)
    (i : ℕ) (ht : ∀ j, i ≤ j → Centered μ (W j) f) :
    Centered μ (⨆ j, W j) f := by
  have hz : Centered μ (generateFrom (pieces μ W)) f := by
    refine Centered.of_pi h.pi upper ⟨.univ,0,univ,.univ,EventuallyEq.rfl⟩ hf ?_
    rintro E ⟨_,j,A,ha,he⟩
    obtain ⟨B,hb,hh⟩ := h.lift_event (le_max_right i j) ha
    rw [Measure.restrict_congr_set (he.trans hh)]
    exact ht (max i j) (le_max_left _ _) _ hb
  exact fun E he => hz E (h.lower _ he)

theorem add_iff {f g : X → Prop} :
    (f =ᵐ[μ + ν] g) ↔ f =ᵐ[μ] g ∧ f =ᵐ[ν] g := by
  simp only [Filter.EventuallyEq,ae_iff,Measure.add_apply,add_eq_zero]

theorem ext [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : Layers (μ + ν) W)
    (hg : m ≤ ⨆ n, W n) (he : ∀ n E, MeasurableSet[W n] E → μ E = ν E) :
    μ = ν := by
  apply Measure.ext
  refine MeasurableSpace.induction_on_inter (m := m) (C := fun A _ => μ A = ν A)
    (le_antisymm (hg.trans h.lower) upper) h.pi (by simp) ?_ ?_ ?_
  · rintro E ⟨_,j,A,ha,hh⟩
    have hk := add_iff.mp hh
    exact (measure_congr hk.1).trans ((he _ _ ha).trans (measure_congr hk.2).symm)
  · intro A ha ih
    rw [measure_compl ha (measure_ne_top _ _),measure_compl ha (measure_ne_top _ _),
      measure_univ,measure_univ,ih]
  intro s hd hs ih
  rw [measure_iUnion hd hs,measure_iUnion hd hs]
  exact tsum_congr ih

end Layers
end Pythagorean.Sating

