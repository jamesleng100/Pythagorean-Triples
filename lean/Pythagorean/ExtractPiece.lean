import Pythagorean.TransitionMean
import Pythagorean.LineVectors
import Pythagorean.CrossEvent
import Pythagorean.CodeSeries

/-!
# Local phase sections and their conditional Fourier coefficients
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

structure Piece (μ : Measure X) (hu : U ≤ m) where
  φ : X → Circle
  meas : Measurable φ
  S : Set X
  known : MeasurableSet[U] S

namespace Piece

variable (s : Piece μ hu)

def cut (E : Set X) (hE : MeasurableSet[U] E) : Piece μ hu :=
  {s with S := s.S ∩ E, known := s.known.inter hE}

def value := s.S.indicator (fun x => (s.φ x:ℂ))

theorem disk : Disk m s.value := (disk_circle s.meas).cut (hu _ s.known)

def vec : Space μ := s.disk.rep.choose

theorem vec_ae : ⇑s.vec =ᵐ[μ] s.value := s.disk.rep.choose_spec.1

def integrand (w : Space μ) (x : X) := conj (s.φ x:ℂ) * w x

theorem integrable (w : Space μ) : Integrable (s.integrand w) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (circ μ s.meas) w).congr
  filter_upwards [circ_apply (μ := μ) s.meas] with x hx
  rw [RCLike.inner_apply',hx]
  rfl

theorem inner (w : Space μ) : ⟪s.vec,w⟫_ℂ = ∫ x in s.S, s.integrand w x ∂μ := by
  rw [← integral_indicator (hu _ s.known),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [s.vec_ae] with x hx
  rw [RCLike.inner_apply',hx]
  by_cases he : x ∈ s.S <;> simp [he,value,integrand]

variable [StandardBorelSpace X]

def coef (w : Space μ) (x : X) := ∫ y, s.integrand w y ∂conditional μ hu x

theorem coef_meas (w : Space μ) : Measurable[U,inferInstance] (s.coef w) := by
  have hm : Measurable (s.integrand w) :=
    (disk_circle s.meas).star.meas.mul (Lp.stronglyMeasurable w).measurable
  unfold coef
  simp only [Components.value]
  exact hm.stronglyMeasurable.integral_condExpKernel.measurable

theorem inner_zero {w : Space μ} (h : ∀ᵐ x ∂μ, x ∈ s.S → s.coef w x = 0) :
    ⟪s.vec,w⟫_ℂ = 0 := by
  rw [s.inner,integral_on hu s.known (s.integrable w).integrableOn]
  exact integral_eq_zero_of_ae ((ae_restrict_iff' (hu _ s.known)).mpr h)

theorem coef_ae {w : Space μ} (h : ∀ E hE, ⟪(s.cut E hE).vec,w⟫_ℂ = 0) :
    ∀ᵐ x ∂μ, x ∈ s.S → s.coef w x = 0 := by
  have he (E : Set X) (hE : MeasurableSet[U] E) :
      (∫ _ in s.S ∩ E, (0:ℂ) ∂μ) = ∫ x in s.S ∩ E, s.integrand w x ∂μ := by
    rw [integral_zero]
    exact ((s.cut E hE).inner w).symm.trans (h E hE) |>.symm
  have hh := mean_on hu s.known (f := fun _ => 0) measurable_const
    (integrable_const _).integrableOn (s.integrable w).integrableOn he
  exact hh.mono fun _ h' hS => (h' hS).symm

end Piece

end Pythagorean.Extraction

