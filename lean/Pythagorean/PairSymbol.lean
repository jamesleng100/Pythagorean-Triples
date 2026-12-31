import Pythagorean.Symbol

/-!
# Cauchy and projection estimates from a scalar limit in mean square
-/

noncomputable section

namespace Pythagorean.Spectrum

open MeasureTheory Filter Pythagorean.Spectrum.Polynomial
open scoped Topology

variable {ι : Type} {u : ι → Weights} {F : Filter ι} {r : Param → D}

def ScalarLimit (u : ι → Weights) (F : Filter ι) (r : Param → D) : Prop :=
  ∀ μ : ProbabilityMeasure Ω, ∃ b : Ω → ℂ, (∀ ω, b ω = 0 ∨ b ω = 1) ∧
    (∀ i, Integrable (fun ω => ‖(average (u i) r).symbol ω - b ω‖^2) (μ : Measure Ω)) ∧
    Tendsto (fun i => ∫ ω, ‖(average (u i) r).symbol ω - b ω‖^2 ∂μ) F (𝓝 0)

theorem difference_estimate (z w b : ℂ) :
    ‖z-w‖^2 ≤ 2 * ‖z-b‖^2 + 2 * ‖w-b‖^2 := by
  have h : ‖z-w‖ ≤ ‖z-b‖ + ‖w-b‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (z-b) (w-b)
  nlinarith [sq_nonneg (‖z-b‖-‖w-b‖),norm_nonneg (z-w)]

theorem square_estimate {z b : ℂ} (h : ‖z‖ ≤ 1) (hb : b = 0 ∨ b = 1) :
    ‖z*z-z‖^2 ≤ 4*‖z-b‖^2 := by
  have hh : ‖z*z-z‖ ≤ 2*‖z-b‖ := by
    rw [← mul_sub_one,norm_mul]
    rcases hb with rfl | rfl
    · rw [sub_zero,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith [norm_sub_le z 1,norm_one (α := ℂ)]
    · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  nlinarith [norm_nonneg (z*z-z)]

theorem integrable_symbol (μ : ProbabilityMeasure Ω) (f : Polynomial) :
    Integrable (fun ω => ‖f.symbol ω‖^2) (μ : Measure Ω) :=
  (f.continuous_symbol.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ScalarLimit.cauchy (h : ScalarLimit u F r) (μ : ProbabilityMeasure Ω) :
    Tendsto (fun t : ι × ι => ∫ ω, ‖((average (u t.1) r).sub
      (average (u t.2) r)).symbol ω‖^2 ∂μ) (F ×ˢ F) (𝓝 0) := by
  obtain ⟨b,_,hb,ht⟩ := h μ
  have hh := ((ht.comp (tendsto_fst (g := F))).const_mul 2).add
    ((ht.comp (tendsto_snd (f := F))).const_mul 2)
  rw [mul_zero,zero_add] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro t
  have h₀ := integral_mono (integrable_symbol μ ((average (u t.1) r).sub (average (u t.2) r)))
    (((hb t.1).const_mul 2).add ((hb t.2).const_mul 2))
    (fun ω => by
      rw [symbol_sub]
      exact difference_estimate _ _ _)
  simp only [Pi.add_apply] at h₀
  rw [integral_add ((hb t.1).const_mul 2) ((hb t.2).const_mul 2),
    integral_const_mul,integral_const_mul] at h₀
  exact h₀

theorem ScalarLimit.idempotent (h : ScalarLimit u F r) (μ : ProbabilityMeasure Ω) :
    Tendsto (fun i => ∫ ω, ‖(((average (u i) r).mul
      (average (u i) r)).sub (average (u i) r)).symbol ω‖^2 ∂μ) F (𝓝 0) := by
  obtain ⟨b,hb,hi,ht⟩ := h μ
  have hh := ht.const_mul 4
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro i
  dsimp only
  rw [← integral_const_mul]
  refine integral_mono (integrable_symbol μ _) ((hi i).const_mul 4) fun ω => ?_
  rw [symbol_sub,symbol_mul]
  exact square_estimate (symbol_bound _ _ _) (hb ω)

end Pythagorean.Spectrum
