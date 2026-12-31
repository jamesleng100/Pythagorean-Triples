import Pythagorean.FiniteCircle
import Pythagorean.PairSymbol
import Pythagorean.SecondQuotient

/-!
# A uniformity test for a finite quotient of the rationals
-/

noncomputable section

namespace Pythagorean.Spectrum

open Filter Finset Pythagorean.Spectrum.Polynomial Recovery
open scoped Topology

variable {G ι : Type} [CommGroup G] {u : ι → Weights} {P : Ultrafilter ι}

def asFreq (χ : D →* Circle) : Ω := ⟨χ,fun _ _ => map_mul χ _ _⟩

def test (χ : G →* Circle) (a x : G) : ℝ := (χ (x / a) : ℂ).re

theorem fourier_indicator [Fintype G] [Fintype (G →* Circle)] (a x : G) :
    {y | y = a}.indicator (fun _ => (1:ℝ)) x =
      (∑ χ : G →* Circle, test χ a x) / Fintype.card G := by
  unfold test
  rw [← Complex.re_sum]
  by_cases h : x = a
  · subst x
    simp [dual_card G,div_self (show (Fintype.card G:ℝ) ≠ 0 by positivity)]
  rw [dual_sum (mt div_eq_one.mp h)]
  simp [h]

theorem rotate_mean (w : Weights) (η : D →* G) (χ : G →* Circle) (a : G) :
    w.mean (fun p => test χ a (η (legTwo p))) =
      ((average w legTwo).symbol (asFreq (χ.comp η)) * (χ (a⁻¹) : ℂ)).re := by
  simp only [Weights.mean,test,div_eq_mul_inv,map_mul,Circle.coe_mul,symbol,
    average,sum_mul,Complex.re_sum,smul_mul_assoc,Complex.smul_re,smul_eq_mul]
  rfl

theorem uniform_of_vanishing [Fintype G] (η : D →* G)
    (h : ∀ χ : G →* Circle, χ ≠ 1 →
      Tendsto (fun i => (average (u i) legTwo).symbol (asFreq (χ.comp η))) P (𝓝 0)) :
    UniformValue u P η := by
  classical
  have : Finite (G →* Circle) := finite_dual G
  let _ := Fintype.ofFinite (G →* Circle)
  intro a
  let L := fun χ : G →* Circle => if χ = 1 then (1:ℝ) else 0
  have ht (χ : G →* Circle) : Tendsto (fun i => (u i).mean fun p => test χ a (η (legTwo p)))
      P (𝓝 (L χ)) := by
    by_cases he : χ = 1
    · subst χ
      simp only [test,MonoidHom.one_apply,Circle.coe_one,Complex.one_re,Weights.mean_const]
      rw [show L 1 = 1 by simp [L]]
      exact tendsto_const_nhds
    · have hh := (Complex.continuous_re.tendsto _).comp ((h χ he).mul_const (χ (a⁻¹):ℂ))
      simp only [Function.comp_def,zero_mul,Complex.zero_re] at hh
      simp only [L,if_neg he,rotate_mean]
      exact hh
  have hs := (tendsto_finsetSum univ fun χ _ => ht χ).div_const (Fintype.card G:ℝ)
  have hl : (∑ χ, L χ) = 1 := by simp [L]
  rw [hl] at hs
  apply hs.congr'
  filter_upwards with i
  rw [← Weights.mean_sum,div_eq_inv_mul,← Weights.mean_mul]
  refine Weights.mean_congr _ fun p _ => ?_
  rw [← div_eq_inv_mul,← fourier_indicator]
  by_cases he : η (legTwo p) = a <;> simp [he]

end Pythagorean.Spectrum
