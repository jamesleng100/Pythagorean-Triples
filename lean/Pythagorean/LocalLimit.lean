import Pythagorean.ShapeWindow
import Pythagorean.Pointwise

/-!
# The second-ratio limit for every locally continuous character
-/

noncomputable section

namespace Pythagorean

open Spectrum Successive Filter Pythagorean.Spectrum.Polynomial
open scoped Topology

theorem Spectrum.symbol_close (w : Weights) (r : Param → D) (ω : Ω)
    {z : ℂ} {ε : ℝ} (h : ∀ p ∈ w.shapes, ‖value (r p) ω - z‖ ≤ ε) :
    ‖(average w r).symbol ω - z‖ ≤ ε := by
  have he : (average w r).symbol ω - z =
      ∑ p ∈ w.shapes, (w.mass p).toReal • (value (r p) ω - z) := by
    simp only [symbol,average,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,w.sum_toReal,one_smul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ w.shapes, (w.mass p).toReal * ε := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h p hp) ENNReal.toReal_nonneg
    _ = ε := w.mean_const _

namespace Sieve

theorem local_limit {ω : Ω} (h : LocalCharacter (phase ω)) :
    Tendsto (fun i => (average (weights i) legTwo).symbol ω) five (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d,e,hd,hh⟩ := h (ε/2) (half_pos hε)
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop e] with l hl
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop d] with r hr
  filter_upwards with a
  obtain ⟨k,y,n⟩ := a
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (symbol_close _ _ _ (fun p hp =>
    (hh p.second p.third (shapes_local hd hr hl k y n p hp)).le)) (half_lt_self hε)

/-- The remaining scalar estimate for this choice of weights. -/
def Cancellation : Prop :=
  ∀ ω : Ω, ¬LocalCharacter (phase ω) →
    Tendsto (fun i => (average (weights i) legTwo).symbol ω) five (𝓝 0)

theorem dichotomy_of_cancellation (h : Cancellation) : Dichotomy weights five := by
  classical
  let b := fun ω => if LocalCharacter (phase ω) then (1:ℂ) else 0
  refine ⟨b,?_,?_,?_⟩
  · intro ω
    unfold b
    split <;> simp
  · intro ω
    unfold b
    split
    · exact local_limit (by assumption)
    · exact h ω (by assumption)
  · intro χ hχ hh
    have he : LocalCharacter (phase (asFreq χ)) := by
      by_contra hn
      simp [b,hn] at hh
    have hp : phase (asFreq χ) = χ := MonoidHom.ext fun _ => rfl
    rw [hp] at he
    exact he.periodic hχ

end Sieve

end Pythagorean
