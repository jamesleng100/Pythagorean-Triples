import Pythagorean.TorsionSpectrum
import Pythagorean.ReverseFatou

/-!
# The pointwise character dichotomy implies both second-ratio estimates

The order of limits is essential. The measure estimate is proved at
the original filter. A refining ultrafilter is used only afterwards.
-/

noncomputable section

namespace Pythagorean.Spectrum

open Filter MeasureTheory Successive Pythagorean.Spectrum.Polynomial
open scoped Topology

variable {ι : Type} {u : ι → Weights} {F : Filter ι} {P : Ultrafilter ι}
  {r : Param → D} {b : Ω → ℂ}

theorem scalar_measurable (hf : Fatou F) (hb : ∀ ω, b ω = 0 ∨ b ω = 1)
    (ht : ∀ ω, Tendsto (fun i => (average (u i) r).symbol ω) F (𝓝 (b ω))) :
    Measurable b := by
  let f (i) (ω) := ((average (u i) r).symbol ω).re
  have hm (i) : Measurable (f i) :=
    (Complex.continuous_re.comp (continuous_symbol (average (u i) r))).measurable
  have hu (i ω) : |f i ω| ≤ 1 := (Complex.abs_re_le_norm _).trans (symbol_bound _ _ _)
  have h : Measurable fun ω => (b ω).re := hf.measurable haar hm hu
    (fun ω => (Complex.continuous_re.tendsto _).comp (ht ω))
  have he : b = fun ω => ((b ω).re : ℂ) := by
    funext ω
    rcases hb ω with hh | hh <;> simp [hh]
  exact he.symm ▸ (Complex.continuous_ofReal.measurable.comp h :
    Measurable fun ω => ((b ω).re : ℂ))

theorem scalar_mean_square (hf : Fatou F) (hb : ∀ ω, b ω = 0 ∨ b ω = 1)
    (ht : ∀ ω, Tendsto (fun i => (average (u i) r).symbol ω) F (𝓝 (b ω))) :
    ScalarLimit u F r := by
  intro μ
  let f (i) (ω) := ‖(average (u i) r).symbol ω - b ω‖^2
  have hm (i) : Measurable (f i) :=
    ((continuous_symbol _).measurable.sub (scalar_measurable hf hb ht)).norm.pow_const _
  have hn (i ω) : 0 ≤ f i ω := sq_nonneg _
  have hu (i ω) : |f i ω| ≤ 4 := by
    rw [abs_of_nonneg (hn i ω)]
    have hx : ‖b ω‖ ≤ 1 := by rcases hb ω with h | h <;> simp [h]
    have hh := (norm_sub_le ((average (u i) r).symbol ω) (b ω)).trans
      (add_le_add (symbol_bound _ _ _) hx)
    unfold f
    nlinarith [norm_nonneg ((average (u i) r).symbol ω - b ω)]
  have hl (ω) : Tendsto (fun i => f i ω) F (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (((ht ω).sub_const (b ω)).norm.pow 2)
  refine ⟨b,hb,?_,hf.dominated hm hu hn hl⟩
  intro i
  exact (integrable_const (4:ℝ)).mono' (hm i).aestronglyMeasurable
    (Eventually.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hu i ω))

def Dichotomy (u : ι → Weights) (F : Filter ι) : Prop :=
  ∃ b : Ω → ℂ, (∀ ω, b ω = 0 ∨ b ω = 1) ∧
    (∀ ω, Tendsto (fun i => (average (u i) legTwo).symbol ω) F (𝓝 (b ω))) ∧
    (∀ χ : D →* Circle, (Set.range χ).Finite → b (asFreq χ) = 1 → PeriodicPrimes χ)

theorem Dichotomy.lift (h : Dichotomy u F) (hf : Fatou F) (hp : (P : Filter ι) ≤ F) :
    ScalarLimit u P legTwo := by
  obtain ⟨b,hb,ht,_⟩ := h
  intro μ
  obtain ⟨g,hg,hi,hh⟩ := scalar_mean_square hf hb ht μ
  exact ⟨g,hg,hi,hh.mono_left hp⟩

theorem Dichotomy.torsion (h : Dichotomy u F) (hp : (P : Filter ι) ≤ F) :
    TorsionLimit u P := by
  obtain ⟨b,hb,ht,he⟩ := h
  intro χ hχ hn
  have hz := (hb (asFreq χ)).resolve_right (fun h => hn (he χ hχ h))
  rw [← hz]
  exact (ht _).mono_left hp

end Pythagorean.Spectrum
