import Pythagorean.JointComponents

/-!
# A family of signed second-leg averages, centred over the whole box
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Spectrum Concentration Spectrum.Polynomial
open scoped InnerProductSpace

variable {I V : Type} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def sample (q : I → D) (a : I → ℝ) : Polynomial :=
  ⟨I,Finset.univ,q,fun x => a x / (Fintype.card I:ℝ)⟩

theorem sample_symbol (q : I → D) (a : I → ℝ) (ω : Ω) :
    (sample q a).symbol ω = cmean (fun x => (a x:ℂ) * value (q x) ω) := by
  simp only [sample,symbol,cmean,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,
    div_mul_eq_mul_div,Finset.sum_div]

theorem sample_inner (q : I → D) (a : I → ℝ) (S : Spectrum.Unitary V) (v w : V) :
    ⟪(sample q a).apply S v,w⟫_ℝ = avg fun x => a x * ⟪S.T (q x) v,w⟫_ℝ := by
  simp only [sample,Polynomial.apply,avg,sum_inner,real_inner_smul_left,div_mul_eq_mul_div,
    Finset.sum_div]

variable (γ : D →* Circle) (b : Bool) (i : Five) (x : Sample i)

def signedWeight (y : Sample i) := part γ b i (refresh i x y)

def noise : Polynomial :=
  (sample (fun y => t i (refresh i x y)) (signedWeight γ b i x)).sub
    ((sample (fun _ => 1) (signedWeight γ b i x)).mul (average (weights i) legTwo))

theorem noise_inner (S : Spectrum.Unitary V) (v w : V) :
    ⟪(noise γ b i x).apply S v,w⟫_ℝ =
      avg fun y => signedWeight γ b i x y *
        ⟪S.T (t i (refresh i x y)) v - S.avg (weights i) legTwo v,w⟫_ℝ := by
  rw [noise,apply_sub,apply_mul,inner_sub_left,sample_inner,sample_inner]
  simp only [S.one,inner_sub_left,mul_sub,avg_sub,Unitary.avg]

theorem noise_symbol (ω : Ω) :
    (noise γ b i x).symbol ω = cmean (fun y => (signedWeight γ b i x y:ℂ) *
      (value (t i (refresh i x y)) ω - (average (weights i) legTwo).symbol ω)) := by
  rw [noise,symbol_sub,symbol_mul,sample_symbol,sample_symbol]
  simp only [value_one,mul_one,mul_sub,mean_sub,Cube.mean_mul_right]

theorem signed_bound (y : Sample i) : ‖(signedWeight γ b i x y:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact component_bound _ _

theorem noise_bound (ω : Ω) : ‖(noise γ b i x).symbol ω‖ ≤ 2 := by
  rw [noise_symbol]
  refine mean_bound fun y => ?_
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (signed_bound γ b i x y)).trans ?_
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (Circle.norm_coe _).le (symbol_bound _ _ _)).trans_eq (by norm_num)

end Pythagorean.Joint

