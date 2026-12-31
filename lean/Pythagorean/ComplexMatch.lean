import Pythagorean.BoundedMatches

/-!
# Modulus and direction of a nonzero complex number
-/

noncomputable section

namespace Pythagorean.Bohr

open Filter Metric
open scoped Topology

def direction : ℂˣ →* Circle where
  toFun z := ⟨(z:ℂ) / (‖(z:ℂ)‖:ℂ),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr z.ne_zero)])⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change (↑(x*y):ℂ) / (‖(↑(x*y):ℂ)‖:ℂ) =
      ((x:ℂ) / (‖(x:ℂ)‖:ℂ)) * ((y:ℂ) / (‖(y:ℂ)‖:ℂ))
    rw [Units.val_mul,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

def logSize (x : ℂˣ) := Real.log ‖(x:ℂ)‖

theorem logSize_mul (a b : ℂˣ) : logSize (a*b) = logSize a + logSize b := by
  rw [logSize,Units.val_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr a.ne_zero)
    (norm_ne_zero_iff.mpr b.ne_zero)]
  rfl

theorem logSize_div (a b : ℂˣ) : logSize (a/b) = logSize a - logSize b := by
  rw [eq_sub_iff_add_eq,← logSize_mul,div_mul_cancel]

theorem polar (a : ℂˣ) :
    (Real.exp (logSize a):ℂ) * (direction a:ℂ) = (a:ℂ) := by
  rw [logSize,Real.exp_log (norm_pos_iff.mpr a.ne_zero)]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a.ne_zero))

variable {I : Type} {P : Ultrafilter I} {x y : I → ℂˣ} {a : ℂˣ} {C : ℝ}

theorem Matches.complex (h : Matches P x a) (hx : ∀ i, |logSize (x i)| ≤ C) :
    Tendsto (fun i => (x i:ℂ)) P (𝓝 (a:ℂ)) := by
  have hc : Continuous (fun z : Circle => (z:ℂ)) := continuous_subtype_val
  have hd := (hc.tendsto _).comp (h.circle direction)
  have hr := (Complex.continuous_ofReal.tendsto _).comp (h.real logSize logSize_mul hx).rexp
  simpa only [Function.comp_def,polar] using hr.mul hd

theorem ratio_limit (h : Matches P (fun i => x i / y i) a)
    (hx : ∀ i, |logSize (x i)| ≤ C) (hy : ∀ i, |logSize (y i)| ≤ C) :
    Tendsto (fun i => (x i:ℂ) - (a:ℂ) * (y i:ℂ)) P (𝓝 0) := by
  have ht := h.complex (C := C+C) (fun i => by
    rw [logSize_div]
    exact (abs_sub _ _).trans (add_le_add (hx i) (hy i)))
  have h₁ := (ht.sub_const (a:ℂ)).norm.mul_const (Real.exp C)
  rw [sub_self,norm_zero,zero_mul] at h₁
  refine squeeze_zero_norm (fun i => ?_) h₁
  have he : (x i:ℂ) - (a:ℂ) * (y i:ℂ) = ((↑(x i/y i):ℂ) - (a:ℂ)) * y i := by
    simp only [sub_mul,← Units.val_mul,div_mul_cancel]
  rw [he,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (y i).ne_zero)).mp
    ((le_abs_self _).trans (hy i))

end Pythagorean.Bohr

