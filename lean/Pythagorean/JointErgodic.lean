import Pythagorean.JointProjection
import Pythagorean.FixedProjection
import Pythagorean.Centered
import Pythagorean.Ergodic

/-!
# Centred events in an ergodic system

An event fixed by a Haar limit is invariant modulo null sets. In an
ergodic system the corresponding sigma algebra is therefore trivial.
-/

noncomputable section

namespace Pythagorean.Joint

open Filter MeasureTheory Set Successive Sieve Spectrum Spectrum.Unitary
open scoped Topology InnerProductSpace

variable {X : Type} [m : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {S : Action μ} {A B : Set X} {r : Param → D}

def centre (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X} (ha : MeasurableSet A) :=
  event μ ha - μ.real A • oneVec μ

theorem centre_apply (ha : MeasurableSet A) :
    ⇑(centre μ ha) =ᵐ[μ] fun x => A.indicator (fun _ => (1:ℝ)) x - μ.real A := by
  filter_upwards [Lp.coeFn_sub (event μ ha) (μ.real A • oneVec μ),
    Lp.coeFn_smul (μ.real A) (oneVec μ),event_apply (μ := μ) ha,one_apply (μ := μ)]
    with x h₁ h₂ h₃ h₄
  simp only [centre,h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul,mul_one]

theorem trivial_event (h : HaarLimit r) (he : Invariant.JointlyErgodic S.T μ)
    (hb : MeasurableSet B) (hf : S.koopman.Fixed weights five r (event μ hb)) :
    event μ hb = 0 ∨ event μ hb = oneVec μ := by
  have hi (q) : S.T q ⁻¹' B =ᵐ[μ] B := by
    have hx : S.koopman.T q (event μ hb) = event μ hb := haar_invariant h hf q
    rw [S.koopman_indicator] at hx
    have hy := event_apply (μ := μ) ((S.preserves q).measurable hb)
    rw [hx] at hy
    filter_upwards [hy,event_apply (μ := μ) hb] with x h₁ h₂
    have h₃ := h₁.symm.trans h₂
    apply propext
    change x ∈ S.T q ⁻¹' B ↔ x ∈ B
    by_cases hp : S.T q x ∈ B <;> by_cases hq : x ∈ B <;>
      simp [Set.indicator,hp,hq] at h₃ ⊢
  rcases he B hb hi with h₀ | h₁
  · left
    have hx : ∀ᵐ x ∂μ, x ∉ B := ae_iff.mpr (by simpa using h₀)
    apply Lp.ext
    filter_upwards [hx,event_apply (μ := μ) hb,Lp.coeFn_zero ℝ 2 μ] with x hx ha hz
    rw [ha,indicator_of_notMem hx,hz]
    rfl
  right
  have hx : ∀ᵐ x ∂μ, x ∈ B := ae_iff.mpr h₁
  apply Lp.ext
  filter_upwards [hx,event_apply (μ := μ) hb,one_apply (μ := μ)] with x hx ha hz
  rw [ha,indicator_of_mem hx,hz]

theorem ergodic_mean (h : HaarLimit r) (he : Invariant.JointlyErgodic S.T μ)
    (ha : MeasurableSet A) :
    Tendsto (fun i => S.koopman.avg (weights i) r (centre μ ha)) five (𝓝 0) := by
  let v := centre μ ha
  have hv : Integrable (⇑v) μ := (Lp.memLp v).integrable fact_one_le_two_ennreal.elim
  have hc : Centered μ (factor S weights five r) (⇑v) := by
    intro B hb
    obtain ⟨hm,hf⟩ := (show FixedEvent S weights five r B from hb)
    rw [← event_integral hm]
    rcases trivial_event h he hm hf with hh | hh
    · rw [hh,inner_zero_left]
    rw [hh]
    simp only [v,centre,oneVec,inner_sub_right,real_inner_smul_right,event_inner,univ_inter,
      probReal_univ,mul_one,sub_self]
  obtain ⟨g,hg⟩ := S.koopman.strong_limit (haar_scalar h) v
  have h₁ := conditional_expectation (S.koopman.fixed_limit (haar_scalar h) hg) hg hv
    (Filter.EventuallyEq.rfl)
  have hz : g = 0 := Lp.ext ((h₁.trans (hc.condExp_zero factor_le hv)).trans
    (Lp.coeFn_zero ℝ 2 μ).symm)
  exact hz ▸ hg

end Pythagorean.Joint

