import Pythagorean.Empirical
import Pythagorean.ComplexMean

/-!
# Bounds for weighted averages of complex tests
-/

noncomputable section

namespace Pythagorean.Weights

open Filter Sieve Spectrum
open scoped Topology Classical

variable (w : Weights)

def complex (f : Param → ℂ) := ∑ a ∈ w.shapes, (w.mass a).toReal • f a

theorem complex_mono (f : Param → ℂ) :
    ‖w.complex f‖ ≤ w.mean (fun a => ‖f a‖) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [mean,norm_smul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,le_refl]

theorem complex_sub (f g : Param → ℂ) :
    w.complex (fun a => f a - g a) = w.complex f - w.complex g := by
  simp only [complex,smul_sub,Finset.sum_sub_distrib]

theorem complex_mul (c : ℂ) (f : Param → ℂ) :
    w.complex (fun a => c * f a) = c * w.complex f := by
  unfold complex
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul_comm _ _ _ |>.symm

theorem complex_of_empirical {I : Type} [Fintype I] [Nonempty I]
    (f : I → Param) (g : Param → ℂ) :
    (empirical f).complex g = cmean (fun i => g (f i)) := by
  simp only [complex,sample_real,Finset.sum_smul,ite_smul,zero_smul]
  rw [Finset.sum_comm,cmean,div_eq_inv_mul,Finset.mul_sum]
  have h (i : I) : f i ∈ (empirical f).shapes :=
    Finset.mem_image_of_mem f (Finset.mem_univ i)
  simp only [Finset.sum_ite_eq,h,if_true,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem symbol_eq (r : Param → D) (ω : Ω) :
    (Polynomial.average w r).symbol ω = w.complex fun a => value (r a) ω := rfl

theorem mean_vanishes {I : Type} {f : I → Param → ℂ} {u : I → Weights} {F : Filter I}
    (h : Tendsto (fun i => (u i).mean fun a => ‖f i a‖) F (𝓝 0)) :
    Tendsto (fun i => (u i).complex (f i)) F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => norm_nonneg _) (fun i => (u i).complex_mono _)

end Pythagorean.Weights
