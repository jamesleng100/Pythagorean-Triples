import Pythagorean.Ordering

/-!
# Repairing almost-everywhere identities of a countable action
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter

variable {Y H : Type*} [MeasurableSpace Y] {μ : Measure Y} {T : Action μ}
  [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableEq H]

theorem Action.invariant_core (T : Action μ) {A : Set Y}
    (ha : MeasurableSet A) (hp : ∀ᵐ y ∂μ, y ∈ A) :
    ∃ B ⊆ A, MeasurableSet B ∧ (∀ᵐ y ∂μ, y ∈ B) ∧
      ∀ q y, T.T q y ∈ B ↔ y ∈ B := by
  let B := ⋂ q : D, T.T q ⁻¹' A
  have mem (y : Y) : y ∈ B ↔ ∀ q, T.T q y ∈ A := mem_iInter
  refine ⟨B,fun y hy => ?_,MeasurableSet.iInter fun q => (T.preserves q).measurable ha,?_,?_⟩
  · simpa only [T.one] using (mem y).mp hy 1
  · simp only [mem, ae_all_iff]
    exact fun q => (T.preserves q).quasiMeasurePreserving.ae hp
  · intro q y
    rw [mem, mem]
    constructor
    · intro hy a
      simpa only [← T.mul, div_mul_cancel] using hy (a/q)
    · intro hy a
      rw [← T.mul]
      exact hy _

theorem Cocycle.repair {b : D → Y → H} (hb : ∀ q, Measurable (b q))
    (ho : ∀ᵐ y ∂μ, b 1 y = 1)
    (hm : ∀ a d, ∀ᵐ y ∂μ, b (a*d) y = b a (T.T d y) * b d y) :
    ∃ c : D → Y → H, Cocycle T c ∧ ∀ q, b q =ᵐ[μ] c q := by
  classical
  let A := {y | b 1 y = 1} ∩ ⋂ a, ⋂ d, {y | b (a*d) y = b a (T.T d y) * b d y}
  have ha : MeasurableSet A :=
    (measurableSet_eq_fun (hb 1) measurable_const).inter <|
      MeasurableSet.iInter fun a => MeasurableSet.iInter fun d =>
        measurableSet_eq_fun (hb _) (((hb a).comp (T.preserves d).measurable).mul (hb d))
  have hp : ∀ᵐ y ∂μ, y ∈ A := by
    simp only [A,mem_inter_iff,mem_ofPred_eq,mem_iInter]
    exact ho.and (ae_all_iff.mpr fun a => ae_all_iff.mpr fun d => hm a d)
  obtain ⟨B,hB,hb',hp',hi⟩ := T.invariant_core ha hp
  let c := fun q => B.piecewise (b q) (fun _ => 1)
  refine ⟨c,⟨fun q => (hb q).piecewise hb' measurable_const,?_,?_⟩,?_⟩
  · intro y
    by_cases h : y ∈ B
    · simp only [c,Set.piecewise,if_pos h]
      exact (hB h).1
    · simp [c,h]
  · intro a d y
    by_cases h : y ∈ B
    · have he : b (a*d) y = b a (T.T d y) * b d y :=
        mem_iInter.mp (mem_iInter.mp (hB h).2 a) d
      simpa only [c,Set.piecewise,if_pos h, if_pos ((hi d y).mpr h)] using he
    · simp [c,h,hi d y]
  · intro q
    filter_upwards [hp'] with y hy
    simp [c,hy]

end Pythagorean
