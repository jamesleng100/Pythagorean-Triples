import Pythagorean.BandMajorant
import Pythagorean.PrincipalDetection
import Pythagorean.FourierMeasure

/-!
# The measure associated to a level-set majorant
-/

noncomputable section

namespace Pythagorean.Bands

open MeasureTheory Spectrum Principal Finset Concentration
open scoped Classical

variable {X : Type} {A : Finset D}

theorem constant_definite : Definite (fun _ => 1) := by
  refine ⟨rfl,fun _ => rfl,?_⟩
  intro F f
  simp only [mul_one,← mul_sum,← sum_mul]
  exact mul_self_nonneg _

def Represents (μ : Measure (DiscreteDual.Ω D)) (F : Finset D) :=
  ∀ q, (∫ ω, (DiscreteDual.value q ω).re ∂μ) = Spectrum.coefficient F q

theorem spectral (hA : 0 < A.card) : ∃ μ, IsProbabilityMeasure μ ∧ Represents μ A := by
  obtain ⟨μ,hμ⟩ := constant_definite.kernel_measure hA
  exact ⟨(μ : Measure Ω),by change IsProbabilityMeasure (μ : Measure Ω); infer_instance,
    fun q => by
      have hm := hμ q
      rw [mul_one] at hm
      exact hm⟩

variable {μ : Measure (DiscreteDual.Ω D)} [IsProbabilityMeasure μ]

theorem wave_average (h : Represents μ A) (s : Finset X) (f : X → D) :
    (∫ ω, (wave s f ω).re ∂μ) = ∑ x ∈ s, Spectrum.coefficient A (f x) := by
  have hi (q : D) : Integrable (fun ω => (DiscreteDual.value q ω).re) μ :=
    (Complex.continuous_re.comp (DiscreteDual.continuous_value q)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ ω, (∑ x ∈ s, DiscreteDual.value (f x) ω).re ∂μ) = _
  simp only [Complex.re_sum]
  rw [integral_finsetSum _ (fun x _ => hi (f x))]
  exact sum_congr rfl fun x _ => h _

theorem wave_second (h : Represents μ A) (s : Finset X) (f : X → D) :
    (∫ ω, ‖wave s f ω‖^2 ∂μ) =
      ∑ x ∈ s, ∑ y ∈ s, Spectrum.coefficient A (f x / f y) := by
  have hi (x : X) : Integrable
      (fun ω => (wave s (fun y => f x / f y) ω).re) μ :=
    (Complex.continuous_re.comp (wave_continuous _ _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [wave_square]
  rw [integral_finsetSum _ (fun x _ => hi x)]
  exact sum_congr rfl fun x _ => wave_average h _ _

end Pythagorean.Bands

