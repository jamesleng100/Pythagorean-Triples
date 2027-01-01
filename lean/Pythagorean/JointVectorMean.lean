import Pythagorean.StrongAverage
import Pythagorean.ReverseFatou
import Pythagorean.FiniteMean

/-!
# A spectral estimate for a varying finite family of operators

Only the conditional average of the absolute values of the symbols
must tend to zero. The number of operators can depend on the index.
-/

noncomputable section

namespace Pythagorean.Spectrum.Polynomial

open Filter MeasureTheory Successive Concentration
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem avg_integral {I : Type} [Fintype I] (S : Unitary V) (v : V)
    {μ : ProbabilityMeasure Ω} (hμ : ∀ f : Polynomial,
      ‖f.apply S v‖^2 = (∫ ω, ‖f.symbol ω‖^2 ∂μ) * ‖v‖^2) (f : I → Polynomial) :
    avg (fun x => ‖(f x).apply S v‖^2) =
      (∫ ω, avg (fun x => ‖(f x).symbol ω‖^2) ∂μ) * ‖v‖^2 := by
  unfold avg
  simp only [hμ]
  rw [integral_div,integral_finsetSum _ (fun x _ => integrable_symbol μ (f x)),
    ← Finset.sum_mul]
  ring

theorem lift_family {I : Five → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (S : Unitary V) (v : V) (f : (i : Five) → I i → Polynomial) {B : ℝ}
    (hb : ∀ i x ω, ‖(f i x).symbol ω‖ ≤ B)
    (ht : ∀ ω, Tendsto (fun i => avg (fun x => ‖(f i x).symbol ω‖)) five (𝓝 0)) :
    Tendsto (fun i => avg (fun x => ‖(f i x).apply S v‖)) five (𝓝 0) := by
  obtain ⟨μ,hμ⟩ := S.spectral_measure v
  let g (i : Five) (ω : Ω) := avg (fun x => ‖(f i x).symbol ω‖^2)
  have hm (i) : Measurable (g i) := by
    have h : Continuous (g i) :=
      (continuous_finsetSum _ fun x _ => ((f i x).continuous_symbol.norm.pow 2)).div_const _
    exact h.measurable
  have hn (i ω) : 0 ≤ g i ω := avg_nonneg (fun x => sq_nonneg _)
  have hu (i ω) : |g i ω| ≤ B^2 := by
    rw [abs_of_nonneg (hn i ω)]
    exact avg_le fun x => pow_le_pow_left₀ (norm_nonneg _) (hb i x ω) 2
  have hl (ω) : Tendsto (fun i => g i ω) five (𝓝 0) := by
    have hh := (ht ω).const_mul B
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun i => hn i ω) fun i => ?_
    rw [← avg_mul]
    exact avg_mono fun x => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hb i x ω) (norm_nonneg _)
  have hh := (fatou_five.dominated (μ := (μ : Measure Ω)) hm hu hn hl).mul_const (‖v‖^2)
  rw [zero_mul] at hh
  apply tendsto_sq_norm_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => sq_nonneg _) fun i => ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact (avg_sq _).trans_eq (avg_integral S v hμ (f i))

end Pythagorean.Spectrum.Polynomial

