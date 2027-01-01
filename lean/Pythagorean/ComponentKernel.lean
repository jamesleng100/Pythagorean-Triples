import Pythagorean.ComponentTests
import Pythagorean.Copy

/-!
# Conditional probability kernels on the ambient measurable space
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set
open scoped ProbabilityTheory

variable {X Y : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [n : MeasurableSpace Y]
  {μ : Measure X}

section Finite

variable [IsFiniteMeasure μ]

theorem integral_mixture (K : Kernel X Y) [IsMarkovKernel K] {f : Y → ℝ}
    (hf : Integrable f (K ∘ₘ μ)) :
    (∫ y, f y ∂(K ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf,Kernel.const_apply]

def ind (A : Set X) := A.indicator fun _ => (1:ℝ)

theorem ind_meas {A : Set X} (ha : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator ha

theorem ind_integrable {A : Set X} (ha : MeasurableSet A) : Integrable (ind A) μ :=
  (integrable_const _).indicator ha

theorem ind_integral {A : Set X} (ha : MeasurableSet A) :
    (∫ x, ind A x ∂μ) = μ.real A := by
  rw [ind,integral_indicator ha,setIntegral_const,smul_eq_mul,mul_one]

theorem real_mixture (K : Kernel X Y) [IsMarkovKernel K] {A : Set Y} (ha : MeasurableSet A) :
    (K ∘ₘ μ).real A = ∫ x, (K x).real A ∂μ := by
  rw [← ind_integral ha,integral_mixture K (ind_integrable ha)]
  exact integral_congr_ae (Eventually.of_forall fun _ => ind_integral ha)

end Finite

variable [IsProbabilityMeasure μ] [StandardBorelSpace X] (hu : U ≤ m)

def base (μ : Measure X) (hu : U ≤ m) : Copy.Base (m := m) (n := m) μ μ id U :=
  ⟨hu,MeasurePreserving.id μ⟩

abbrev conditional (μ : Measure X) [IsProbabilityMeasure μ] (hu : U ≤ m) :=
  (base μ hu).kernel

theorem value (x : X) : conditional μ hu x = condExpKernel μ U x := by
  rw [conditional,Copy.Base.kernel,Kernel.comap_apply]
  rfl

theorem stationary : conditional μ hu ∘ₘ μ = μ := by
  rw [← Measure.snd_compProd]
  exact (base μ hu).second.map_eq

theorem local_mean {f : X → ℝ} (hf : Integrable f μ) :
    (fun x => ∫ y, f y ∂conditional μ hu x) =ᵐ[μ] μ[f | U] :=
  (base μ hu).kernel_integral hf

include hu in
theorem passes {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂conditional μ hu x, p y :=
  Measure.ae_ae_of_ae_comp (by rwa [stationary])

theorem local_mass {A : Set X} (ha : MeasurableSet A) :
    (fun x => (conditional μ hu x).real A) =ᵐ[μ] μ[ind A | U] := by
  refine EventuallyEq.trans ?_ (local_mean hu (ind_integrable ha))
  exact Eventually.of_forall fun _ => (ind_integral ha).symm

theorem mass_meas {A : Set X} (ha : MeasurableSet A) :
    Measurable[U,inferInstance] (fun x => (conditional μ hu x).real A) := by
  simp only [value,Measure.real]
  exact (measurable_condExpKernel ha).ennreal_toReal

theorem mean_meas {f : X → ℝ} (hf : Measurable f) :
    Measurable[U,inferInstance] (fun x => ∫ y, f y ∂conditional μ hu x) := by
  simp only [value]
  exact (hf.stronglyMeasurable.integral_condExpKernel).measurable

end Pythagorean.Components

