import Pythagorean.PrincipalSamples
import Pythagorean.PrincipalCoset
import Pythagorean.PrincipalWave
import Pythagorean.PrincipalCost
import Pythagorean.ComplexMean

/-!
# Uniform Fourier comparison implies uniform coset comparison
-/

noncomputable section

namespace Pythagorean.Principal

open MeasureTheory DiscreteDual Sieve Concentration
open scoped Classical

variable {X Y G A : Type} [Fintype X] [Fintype Y] [CommGroup G] [CommGroup A]
    {f : X → G} {g : Y → G} {ε : ℝ}

def coefficient (f : X → G) (χ : G →* Circle) := cmean fun x => (χ (f x):ℂ)

def Close (f : X → G) (g : Y → G) (ε : ℝ) :=
  ∀ χ : G →* Circle, ‖coefficient f χ - coefficient g χ‖ ≤ ε

def signal (π : G →* A) (u : G) (f : X → G) (ω : Ω A) :=
  (wave Finset.univ (fun x => π (f x) / π u) ω).re / Fintype.card X

theorem signal_int (π : G →* A) (u : G) (f : X → G) :
    Integrable (signal π u f) (haar A) :=
  (wave_re_integrable Finset.univ (fun x => π (f x) / π u)).div_const _

theorem signal_integral {C : Set G} {u : G} (hc : Cosetal C) (hu : u ∈ C) (f : X → G) :
    (∫ ω, signal (QuotientGroup.mk' (differences hc hu)) u f ω
      ∂haar (G ⧸ differences hc hu)) = empirical f C := by
  unfold signal
  rw [integral_div,wave_re_integral]
  simp only [div_eq_one,quotient_test,empirical,avg]

theorem signal_eq (π : G →* A) (u : G) (f : X → G) (ω : Ω A) :
    signal π u f ω = (coefficient f ((phase ω).comp π) * value (π u)⁻¹ ω).re := by
  have hv (a b : A) : value (a/b) ω = value a ω * value b⁻¹ ω := by
    rw [value,value,value,div_eq_mul_inv,map_mul,Circle.coe_mul]
  simp only [signal,wave,hv,← Finset.sum_mul,coefficient,cmean,MonoidHom.comp_apply]
  rw [div_mul_eq_mul_div,← Complex.ofReal_natCast,Complex.div_ofReal_re]
  rfl

theorem signal_diff (h : Close f g ε) (π : G →* A) (u : G) (ω : Ω A) :
    |signal π u f ω - signal π u g ω| ≤ ε := by
  rw [signal_eq,signal_eq,← Complex.sub_re,← sub_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,value,Circle.norm_coe,mul_one]
  exact h _

theorem fourier_near (he : 0 ≤ ε) (h : Close f g ε) :
    Near (empirical f) (empirical g) ε := by
  intro C hc
  by_cases hx : C.Nonempty
  · obtain ⟨u,hu⟩ := hx
    let π := QuotientGroup.mk' (differences hc hu)
    rw [← signal_integral hc hu f,← signal_integral hc hu g,
      ← integral_sub (signal_int π u f) (signal_int π u g),← Real.norm_eq_abs]
    have h₁ := norm_integral_le_integral_norm
      (μ := haar (G ⧸ differences hc hu)) (fun ω => signal π u f ω - signal π u g ω)
    refine h₁.trans ?_
    have h₂ := integral_mono ((signal_int π u f).sub (signal_int π u g)).norm
      (integrable_const ε) (fun ω => by
        change ‖signal π u f ω - signal π u g ω‖ ≤ ε
        rw [Real.norm_eq_abs]
        exact signal_diff h π u ω)
    rwa [integral_const,probReal_univ,one_smul] at h₂
  rw [Set.not_nonempty_iff_eq_empty.mp hx,(empirical f).empty,(empirical g).empty,sub_self,abs_zero]
  exact he

end Pythagorean.Principal

