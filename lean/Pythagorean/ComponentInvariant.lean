import Pythagorean.ComponentTower
import Pythagorean.JointFirst

/-!
# Disintegration over the fixed events of the first-leg averages
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set Spectrum Joint Sieve
  Relative Successive
open scoped ProbabilityTheory symmDiff

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {T : Action μ}

abbrev invariants (T : Action μ) := factor T weights five legOne

theorem invariants_le (T : Action μ) : invariants T ≤ m := factor_le

theorem invariant_ae (hs : Cube.Structure) {A : Set X}
    (ha : MeasurableSet[invariants T] A) (q : D) : T.T q ⁻¹' A =ᵐ[μ] A := by
  obtain ⟨hm,hf⟩ := (show FixedEvent T weights five legOne A from ha)
  have hx : T.koopman.T q (event μ hm) = event μ hm := haar_invariant (first_haar hs) hf q
  rw [T.koopman_indicator] at hx
  have hy := event_apply (μ := μ) ((T.preserves q).measurable hm)
  rw [hx] at hy
  filter_upwards [hy,event_apply (μ := μ) hm] with x h₁ h₂
  have h₃ := h₁.symm.trans h₂
  apply propext
  change x ∈ T.T q ⁻¹' A ↔ x ∈ A
  by_cases hp : T.T q x ∈ A <;> by_cases hq : x ∈ A <;>
    simp [Set.indicator,hp,hq] at h₃ ⊢

theorem invariant_le (hs : Cube.Structure) {ι : Type} {w : Family ι}
    (hc : Family.ClosedFactor T w U) : invariants T ≤ U := by
  intro A ha
  have hm := invariants_le T _ ha
  refine hc.2.2 A ⟨hm,fun ε hε => ⟨Unit,inferInstance,Eventually.of_forall fun i => ?_⟩⟩
  refine ⟨fun _ => A,fun _ _ => (),fun _ => hm,fun _ j => ?_,?_⟩
  · cases j
    simp
  have h₀ (p) : μ.real ((T.T (w.r p) ⁻¹' A) ∆ A) = 0 := by
    have he : ∀ᵐ x ∂μ, x ∉ (T.T (w.r p) ⁻¹' A) ∆ A := by
      filter_upwards [invariant_ae hs ha (w.r p)] with x hx
      change (x ∈ T.T (w.r p) ⁻¹' A) = (x ∈ A) at hx
      simp [mem_symmDiff,hx]
    have hz : μ ((T.T (w.r p) ⁻¹' A) ∆ A) = 0 := measure_eq_zero_iff_ae_notMem.mpr he
    rw [Measure.real,hz,ENNReal.toReal_zero]
  change (w.u i).mean (fun p => μ.real ((T.T (w.r p) ⁻¹' A) ∆ A)) < ε
  simpa only [h₀,Weights.mean_const] using hε

variable [StandardBorelSpace X]

abbrev component (T : Action μ) := conditional μ (invariants_le T)

theorem preserving (hs : Cube.Structure) (T : Action μ) :
    ∀ᵐ x ∂μ, ∀ q, MeasurePreserving (T.T q) (component T x) (component T x) := by
  apply ae_all_iff.mpr
  intro q
  have hm := (T.preserves q).measurable
  have he : ∀ᵐ x ∂μ, (component T x).map (T.T q) = component T x := by
    apply ae_ext
    intro B hb
    have hB := sample_meas hb
    have hg := ind_integrable (μ := μ) hB
    have hk : μ[ind B ∘ T.T q | invariants T] =ᵐ[μ] μ[ind B | invariants T] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (invariants_le T) hg
        (fun _ _ _ => integrable_condExp.integrableOn) ?_
        stronglyMeasurable_condExp.aestronglyMeasurable
      intro E hE _
      rw [setIntegral_condExp (invariants_le T) ((T.preserves q).integrable_comp_of_integrable hg) hE,
        ← setIntegral_congr_set (invariant_ae hs hE q)]
      exact (T.preserves q).setIntegral_preimage_emb (T.embedding q) (ind B) E
    have hid : ind (T.T q ⁻¹' B) = ind B ∘ T.T q := by
      funext x
      by_cases hx : T.T q x ∈ B <;> simp [ind,hx]
    have hh := local_mass (μ := μ) (invariants_le T) (hm hB)
    rw [hid] at hh
    filter_upwards [hh.trans (hk.trans (local_mass (invariants_le T) hB).symm)] with x hx
    rw [Measure.real,Measure.map_apply hm hB]
    exact hx
  exact he.mono fun _ h => ⟨hm,h⟩

def onComponent (T : Action μ) (x : X)
    (h : ∀ q, MeasurePreserving (T.T q) (component T x) (component T x)) :
    Action (component T x) :=
  ⟨T.T,T.one,T.mul,h⟩

end Pythagorean.Components

