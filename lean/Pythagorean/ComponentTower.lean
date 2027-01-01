import Pythagorean.ComponentKernel
import Pythagorean.Fibres

/-!
# Stationarity and equivariance of conditional measures

The identities are simultaneous for all sets on the target, including
after the outer measure has been disintegrated.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set
open scoped ProbabilityTheory ENNReal

variable {X : Type} {U V : MeasurableSpace X} [m : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem tower (hv : V ≤ m) (hu : U ≤ m) (hle : V ≤ U) :
    ∀ᵐ x ∂μ, conditional μ hu ∘ₘ conditional μ hv x = conditional μ hv x := by
  apply ae_ext
  intro A ha
  have hm := sample_meas ha
  have he := local_mass (μ := μ) hu hm
  have hi : Integrable (fun y => (conditional μ hu y).real A) μ :=
    integrable_condExp.congr he.symm
  have hx := ((local_mean hv hi).trans (condExp_congr_ae he)).trans
    ((condExp_condExp_of_le hle hu).trans (local_mass hv hm).symm)
  filter_upwards [hx] with x hx
  exact (real_mixture _ hm).trans hx

theorem constant (hu : U ≤ m) {f : X → ℝ} (hf : Measurable[U,inferInstance] f) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, f y = f x :=
  Measure.ae_ae_of_ae_compProd ((base μ hu).same_code hf)

theorem same_kernel (hu : U ≤ m) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, conditional μ hu y = conditional μ hu x := by
  letI : Countable (samples X) := (samples_countable X).to_subtype
  have he (A : samples X) := constant (μ := μ) hu
    (mass_meas (μ := μ) hu (sample_meas A.2))
  filter_upwards [ae_all_iff.mpr he] with x hx
  apply ae_ext
  exact fun A ha => hx ⟨A,ha⟩

theorem equivariant {T : Action μ} (hu : U ≤ m) (hi : T.Invariant U) (q : D) :
    ∀ᵐ x ∂μ, MeasurePreserving (T.T q) (conditional μ hu x) (conditional μ hu (T.T q x)) := by
  have hm := (T.preserves q).measurable
  have he : ∀ᵐ x ∂μ, (conditional μ hu x).map (T.T q) = conditional μ hu (T.T q x) := by
    apply ae_ext
    intro A ha
    have hA := sample_meas ha
    have hid : ind (T.T q ⁻¹' A) = ind A ∘ T.T q := by
      funext x
      by_cases hx : T.T q x ∈ A <;> simp [ind,hx]
    have hh := local_mass (μ := μ) hu (hm hA)
    rw [hid] at hh
    have hh' := hh.trans ((Action.condExp_comp hi hu q (ind_integrable hA)).symm.trans
      ((T.preserves q).quasiMeasurePreserving.ae (local_mass hu hA).symm))
    filter_upwards [hh'] with x hx
    rw [Measure.real,Measure.map_apply hm hA]
    exact hx
  exact he.mono fun _ h => ⟨hm,h⟩

end Pythagorean.Components

