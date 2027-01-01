import Pythagorean.JointErgodic

/-!
# Real conditional expectation as a vector projection

Under an invariant factor, a translated projection has the same
pairing with the projection as the translate of the original vector.
-/

noncomputable section

namespace Pythagorean.Joint

open MeasureTheory Filter Spectrum
open scoped InnerProductSpace

variable {X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {S : Action μ}
  (hw : W ≤ m) (f g : Lp ℝ 2 μ)

def project (hw : W ≤ m) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := condExpL2 ℝ ℝ hw f

theorem project_apply : ⇑(project hw f) =ᵐ[μ] μ[⇑f | W] := by
  have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) hw
  rw [Lp.toLp_coeFn] at h
  exact h

theorem project_measurable : AEStronglyMeasurable[W] (⇑(project hw f)) μ :=
  stronglyMeasurable_condExp.aestronglyMeasurable.congr (project_apply hw f).symm

theorem project_inner (hg : AEStronglyMeasurable[W] (⇑g) μ) :
    ⟪project hw f,g⟫_ℝ = ⟪f,g⟫_ℝ :=
  inner_condExpL2_eq_inner_fun hw f g hg

theorem project_zero (hf : Centered μ W (⇑f)) : project hw f = 0 := by
  have hi := (Lp.memLp f).integrable fact_one_le_two_ennreal.elim
  exact Lp.ext (((project_apply hw f).trans (hf.condExp_zero hw hi)).trans
    (Lp.coeFn_zero ℝ 2 μ).symm)

include hw in
theorem orthogonal_projection (hf : Centered μ W (⇑f))
    (hg : AEStronglyMeasurable[W] (⇑g) μ) : ⟪f,g⟫_ℝ = 0 := by
  rw [← project_inner hw f g hg,project_zero hw f hf,inner_zero_left]

theorem project_correlation (hi : S.Invariant W) (q : D) :
    ⟪S.koopman.T q (project hw f),project hw f⟫_ℝ =
      ⟪S.koopman.T q f,project hw f⟫_ℝ := by
  have hq : Measurable[W,W] (S.T q⁻¹) := fun _ ha => hi q⁻¹ _ ha
  have hg : AEStronglyMeasurable[W] (⇑(S.koopman.T q⁻¹ (project hw f))) μ := by
    have ha : ⇑(S.koopman.T q⁻¹ (project hw f)) =ᵐ[μ] (μ[⇑f | W]) ∘ S.T q⁻¹ :=
      (S.koopman_apply _ _).trans
        ((S.preserves _).quasiMeasurePreserving.ae (project_apply hw f))
    exact (stronglyMeasurable_condExp.comp_measurable hq).aestronglyMeasurable.congr ha.symm
  rw [← (S.koopman.T q⁻¹).inner_map_map,← (S.koopman.T q⁻¹).inner_map_map (S.koopman.T q f),
    ← S.koopman.mul,← S.koopman.mul,inv_mul_cancel,S.koopman.one,S.koopman.one]
  exact project_inner hw f _ hg

end Pythagorean.Joint

