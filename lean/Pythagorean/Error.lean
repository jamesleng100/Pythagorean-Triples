import Pythagorean.Joining

/-!
# Localizing a small approximation error

First select a base cell using the conditional expectation of the total
error. Stability then controls the two errors separately on every smaller
reference rectangle.
-/

noncomputable section

namespace Pythagorean.Reference

open MeasureTheory Set Filter
open scoped ENNReal

variable {V : Type*} {W : MeasurableSpace V} [m : MeasurableSpace V] {ν : Measure V} [IsFiniteMeasure ν]
  {J : Joining ν} {ε : ℝ}

theorem small_cell {D : Set V} (hm : MeasurableSet D)
    {e : V → ℝ} (he : Integrable e ν) (hn : 0 ≤ᵐ[ν] e)
    (h : (∫ v, e v ∂ν) < ε * ν.real D) :
    0 < ν (D ∩ {v | e v ≤ ε}) := by
  by_contra! hz
  have h0 : ∀ᵐ v ∂ν, v ∈ D → ε ≤ e v := by
    rw [ae_iff]
    apply measure_mono_null _ (nonpos_iff_eq_zero.mp hz)
    intro v hv
    change ¬ (v ∈ D → ε ≤ e v) at hv
    rw [Classical.not_imp, not_le] at hv
    exact ⟨hv.1, hv.2.le⟩
  have hl := setIntegral_mono_on_ae (integrable_const ε) he.integrableOn hm h0
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hl
  exact h.not_ge (hl.trans (setIntegral_le_integral he hn))

theorem conditional_cell (hW : W ≤ m) {D : Set V} (hm : MeasurableSet[W] D)
    {R : V → ℝ} (_hr : Integrable R ν) (hn : 0 ≤ᵐ[ν] R)
    (h : (∫ v, R v ∂ν) < ε * ν.real D) :
    ∃ H : Set V, MeasurableSet[W] H ∧ 0 < ν H ∧ H ⊆ D ∧
      ∀ v ∈ H, (ν[R | W]) v ≤ ε := by
  have h' : (∫ v, (ν[R | W]) v ∂ν) < ε * ν.real D := by rw [integral_condExp hW]; exact h
  exact ⟨D ∩ {v | (ν[R | W]) v ≤ ε},
    hm.inter (measurableSet_le stronglyMeasurable_condExp.measurable measurable_const),
    small_cell (hW D hm) integrable_condExp (condExp_nonneg hn) h',
    inter_subset_left, fun _ hv => hv.2⟩

omit [IsFiniteMeasure ν] in
/-- A pointwise bound on the base controls the integral over a rectangle. -/
theorem block_upper {A B : Set V} (hm : MeasurableSet (block A B))
    {i : Three V → V} (hi : MeasurePreserving i J.law ν)
    (hb : ∀ t ∈ block A B, i t ∈ B)
    {f : V → ℝ} (hf : Integrable f ν) (he : ∀ v ∈ B, f v ≤ ε) :
    (∫ t in block A B, f (i t) ∂J.law) ≤ ε * J.law.real (block A B) := by
  have hu := setIntegral_mono_on (hi.integrable_comp_of_integrable hf).integrableOn
    (integrable_const ε) hm (fun t ht => he _ (hb t ht))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hu
  exact hu

theorem block_errors (hW : W ≤ m) (hs : J.Stable W)
    {A B : Set V} (ha : MeasurableSet A) (hb : MeasurableSet[W] B)
    {R : V → ℝ} (hr : Integrable R ν) (he : ∀ v ∈ B, (ν[R | W]) v ≤ ε) :
    (∫ t in block A B, R (mid t) ∂J.law) ≤ ε * J.law.real (block A B) ∧
    (∫ t in block A B, R (right t) ∂J.law) ≤ ε * J.law.real (block A B) := by
  have hm := measurable_block ha (hW B hb)
  obtain ⟨h₂,h₃⟩ := hs A B ha hb R (ν[R | W]) hr integrable_condExp
    (fun _ h => (setIntegral_condExp hW hr h).symm)
  rw [h₂,h₃]
  exact ⟨block_upper hm J.snd (fun _ ht => ht.2.1) integrable_condExp he,
    block_upper hm J.thd (fun _ ht => ht.2.2) integrable_condExp he⟩

end Pythagorean.Reference
