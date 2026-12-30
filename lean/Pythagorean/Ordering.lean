import Pythagorean.Action

/-!
# Transporting the orders by a compact group cocycle

The skew action is measure preserving for any probability on the group
which is invariant under left translations. The full product measure is
used here. Ergodicity of the skew extension is a separate question.
-/

noncomputable section

namespace Pythagorean

open Set MeasureTheory Filter

variable {Y H : Type*} [MeasurableSpace Y] [Group H] [MeasurableSpace H]
  {μ : Measure Y} {T : Action μ}

structure Cocycle (T : Action μ) (b : D → Y → H) : Prop where
  measurable : ∀ q, Measurable (b q)
  one : ∀ y, b 1 y = 1
  mul : ∀ a d y, b (a*d) y = b a (T.T d y) * b d y

namespace Cocycle

variable {b : D → Y → H}

def skew (T : Action μ) (b : D → Y → H) (q : D) (w : Y × H) : Y × H :=
  (T.T q w.1, b q w.1 * w.2)

variable [MeasurableMul₂ H] [IsProbabilityMeasure μ] {η : Measure H}
  [IsProbabilityMeasure η]

omit [IsProbabilityMeasure μ] in
theorem skew_measurable (hb : Cocycle T b) (q : D) : Measurable (skew T b q) :=
  ((T.preserves q).measurable.comp measurable_fst).prodMk
    (((hb.measurable q).comp measurable_fst).mul measurable_snd)

theorem preserves (hb : Cocycle T b)
    (hl : ∀ a : H, MeasurePreserving (fun h => a*h) η η) (q : D) :
    MeasurePreserving (skew T b q) (μ.prod η) (μ.prod η) := by
  have hm := hb.skew_measurable q
  refine ⟨hm, Measure.ext_prod ?_⟩
  intro A B ha hc
  rw [Measure.map_apply hm (ha.prod hc), Measure.prod_apply (hm (ha.prod hc)), Measure.prod_prod]
  have he (y : Y) : η (Prod.mk y ⁻¹' (skew T b q ⁻¹' (A ×ˢ B))) =
      (T.T q ⁻¹' A).indicator (fun _ => η B) y := by
    by_cases hy : T.T q y ∈ A
    · rw [indicator_of_mem (show y ∈ T.T q ⁻¹' A from hy)]
      have heq : Prod.mk y ⁻¹' (skew T b q ⁻¹' (A ×ˢ B)) = (fun h => b q y*h) ⁻¹' B := by
        ext x
        simp [skew, hy]
      rw [heq]
      exact (hl _).measure_preimage hc.nullMeasurableSet
    · have heq : Prod.mk y ⁻¹' (skew T b q ⁻¹' (A ×ˢ B)) = ∅ := by
        ext x
        simp [skew,hy]
      simp [hy,heq]
  simp only [he]
  rw [lintegral_indicator ((T.preserves q).measurable ha), setLIntegral_const,
    (T.preserves q).measure_preimage ha.nullMeasurableSet, mul_comm]

def action (hb : Cocycle T b)
    (hl : ∀ a : H, MeasurePreserving (fun h => a*h) η η) : Action (μ.prod η) where
  T := skew T b
  one w := by simp [skew,T.one,hb.one]
  mul a d w := by simp [skew,T.mul,hb.mul,mul_assoc]
  preserves := hb.preserves hl

end Cocycle

end Pythagorean

