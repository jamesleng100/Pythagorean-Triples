import Pythagorean.Mean
import Pythagorean.Energy

/-!
# A finite weighted second-moment estimate

All parameters are averaged twice, independently with the same law.
This is the Cauchy--Schwarz step in the relative approximation argument.
-/

noncomputable section

namespace Pythagorean.Weights

open MeasureTheory Set Filter

variable {Ω I : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
  {g : Param → Ω → ℝ} (w : Weights)

theorem mean_sub (f g : Param → ℝ) :
    w.mean (fun p => f p - g p) = w.mean f - w.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_sum (s : Finset I) (a : I → Param → ℝ) :
    w.mean (fun p => ∑ i ∈ s, a i p) = ∑ i ∈ s, w.mean (a i) := by
  simp only [mean,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_square (a : Param → ℝ) :
    w.mean (fun p => w.mean fun q => a p * a q) = (w.mean a)^2 := by
  simp only [mean_mul]
  rw [show (fun p => a p * w.mean a) = (fun p => w.mean a * a p) by
    funext p; rw [mul_comm], mean_mul, sq]

theorem integrable_mean (hg : ∀ p, Integrable (g p) ρ) :
    Integrable (fun x => w.mean fun p => g p x) ρ :=
  integrable_finsetSum _ fun p _ => (hg p).const_mul _

theorem integral_mean (hg : ∀ p, Integrable (g p) ρ) :
    (∫ x, w.mean (fun p => g p x) ∂ρ) = w.mean (fun p => ∫ x, g p x ∂ρ) := by
  unfold mean
  rw [integral_finsetSum _ (fun p _ => (hg p).const_mul (w.mass p).toReal)]
  simp only [integral_const_mul]

theorem gram (hh : ∀ p q, Integrable (fun x => g p x * g q x) ρ) :
    Integrable (fun x => (w.mean fun p => g p x)^2) ρ ∧
    (∫ x, (w.mean fun p => g p x)^2 ∂ρ) =
      w.mean (fun p => w.mean (fun q => ∫ x, g p x * g q x ∂ρ)) := by
  have h (p) : Integrable (fun x => w.mean fun q => g p x * g q x) ρ :=
    w.integrable_mean (hh p)
  have eq : (fun x => (w.mean fun p => g p x)^2) =
      (fun x => w.mean fun p => w.mean fun q => g p x * g q x) :=
    funext fun x => (w.mean_square fun p => g p x).symm
  rw [eq]
  refine ⟨w.integrable_mean h,?_⟩
  rw [w.integral_mean h]
  exact w.mean_congr fun p _ => w.integral_mean (hh p)

variable [IsProbabilityMeasure ρ]

theorem gram_bound (hg : ∀ p, Integrable (g p) ρ)
    (hh : ∀ p q, Integrable (fun x => g p x * g q x) ρ) (E : Set Ω) :
    |w.mean (fun p => ∫ x in E, g p x ∂ρ)| ≤
      Real.sqrt (w.mean (fun p => w.mean (fun q => ∫ x, g p x * g q x ∂ρ))) := by
  let f := fun x => w.mean (fun p => g p x)
  have hi : Integrable f ρ := w.integrable_mean hg
  obtain ⟨h2,he⟩ := w.gram hh
  rw [← w.integral_mean (ρ := ρ.restrict E) (fun p => (hg p).integrableOn),← he,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_le_integral hi.norm (Eventually.of_forall fun _ => norm_nonneg _)).trans ?_)
  apply Real.le_sqrt_of_sq_le
  have hsq : Integrable (fun x => ‖f x‖^2) ρ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (show Integrable (fun x => f x^2) ρ from h2)
  have h := Reference.second_moment (p := fun x => ‖f x‖) (δ := ∫ x, ‖f x‖ ∂ρ)
    (integral_nonneg fun _ => norm_nonneg _) hi.norm hsq (by rw [probReal_univ,mul_one])
  simp only [probReal_univ,mul_one,Real.norm_eq_abs,sq_abs] at h ⊢
  exact h

end Pythagorean.Weights
