import Pythagorean.Copy

/-!
# Equivariance of the relative copy

The transformations preserve the conditional law over an invariant factor.
The proof takes place modulo null sets, so the action on the product space
does not need choices of equivariant versions of the conditional measures.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Set Filter

variable {Y R : Type*} {U : MeasurableSpace Y} [n : MeasurableSpace Y]
  [m : MeasurableSpace R] {μ : Measure Y} {η : Measure R}
  [IsProbabilityMeasure μ] {T : Action μ}

theorem Action.condExp_comp (hi : T.Invariant U) (hU : U ≤ n) (q : D)
    {f : Y → ℝ} (hf : Integrable f μ) :
    (μ[f | U]) ∘ T.T q =ᵐ[μ] μ[f ∘ T.T q | U] := by
  have ht : Measurable[U,U] (T.T q) := fun _ ha => hi q _ ha
  have hg := (T.preserves q).integrable_comp_of_integrable hf
  have hp : Integrable (μ[f | U]) μ := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hU hg
    (fun _ _ _ => ((T.preserves q).integrable_comp_of_integrable hp).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable ht).aestronglyMeasurable
  intro A ha _
  let B := T.T q⁻¹ ⁻¹' A
  have hb : MeasurableSet[U] B := hi _ _ ha
  have he : A = T.T q ⁻¹' B := by
    ext x
    simp only [B,mem_preimage,← T.mul,inv_mul_cancel,T.one]
  rw [he]
  simp only [Function.comp_apply]
  rw [(T.preserves q).setIntegral_preimage_emb (T.embedding q),
    (T.preserves q).setIntegral_preimage_emb (T.embedding q)]
  exact setIntegral_condExp hU hf hb

namespace Copy

variable [StandardBorelSpace Y] [IsProbabilityMeasure η]
  {π : R → Y} {S : Action η}

theorem Base.diagonal (h : Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w)) (q : D) :
    MeasurePreserving (Prod.map (S.T q) (T.T q)) h.law h.law := by
  have hm : Measurable (Prod.map (S.T q) (T.T q)) :=
    ((S.preserves q).measurable.comp measurable_fst).prodMk
      ((T.preserves q).measurable.comp measurable_snd)
  refine ⟨hm, Measure.ext_prod ?_⟩
  intro A B ha hb
  rw [Measure.map_apply hm (ha.prod hb)]
  change h.law ((S.T q ⁻¹' A) ×ˢ (T.T q ⁻¹' B)) = h.law (A ×ˢ B)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change h.law.real _ = h.law.real _
  rw [h.rectangle ((S.preserves q).measurable ha) ((T.preserves q).measurable hb),
    h.rectangle ha hb]
  let f := B.indicator (fun _ => (1:ℝ))
  have hf : Integrable f μ := (integrable_const _).indicator hb
  have hq : (T.T q ⁻¹' B).indicator (fun _ => (1:ℝ)) = f ∘ T.T q := by
    funext y
    by_cases hy : T.T q y ∈ B <;> simp [f,hy]
  rw [hq, ← (S.preserves q).setIntegral_preimage_emb (S.embedding q)
    (fun w => (μ[f | U]) (π w)) A]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [h.proj.quasiMeasurePreserving.ae (Action.condExp_comp hi h.le q hf), he q]
    with w hw hw'
  rw [hw']
  exact hw.symm

def Base.action (h : Base η μ π U) (hi : T.Invariant U)
    (he : ∀ q, ∀ᵐ w ∂η, π (S.T q w) = T.T q (π w)) : Action h.law where
  T q := Prod.map (S.T q) (T.T q)
  one v := by simp [Prod.map, S.one, T.one]
  mul a b v := by simp [Prod.map,S.mul,T.mul]
  preserves := h.diagonal hi he

end Copy

end Pythagorean

