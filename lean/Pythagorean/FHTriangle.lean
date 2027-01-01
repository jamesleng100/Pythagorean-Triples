import Pythagorean.FHMixed

/-!
# An elementary triangle bound for powered Gowers norms
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {X : Type} [AddCommGroup X] [Fintype X]

def factor : ℕ → ℝ
  | 0 => 2
  | n+1 => 2*(factor n)^2

theorem factor_ge (d : ℕ) : 1 ≤ factor d := by
  induction d with
  | zero => rw [factor]; norm_num
  | succ d ih => rw [factor]; nlinarith

theorem factor_pos (d : ℕ) : 0 < factor d := zero_lt_one.trans_le (factor_ge d)

omit [Fintype X] in
theorem diff_add (h : X) (f g : X → ℂ) :
    diff h (f+g) = (diff h f + cross h f g) + (diff h g + cross h g f) := by
  funext x
  simp only [diff,cross,Pi.add_apply,map_add]
  ring

theorem moment_add (d : ℕ) (f g : X → ℂ) :
    moment d (f+g) ≤ factor d * (moment d f + moment d g) := by
  induction d generalizing f g with
  | zero =>
    have he : cmean (f+g) = cmean f + cmean g := by
      simp only [cmean,Pi.add_apply,sum_add_distrib,add_div]
    rw [moment,moment,moment,factor,he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖cmean f‖ - ‖cmean g‖)])
  | succ d ih =>
    have hp := (factor_pos d).le
    have ht (h : X) : moment d (diff h (f+g)) ≤
        factor d * (factor d * (moment d (diff h f) + moment d (cross h f g)) +
          factor d * (moment d (diff h g) + moment d (cross h g f))) := by
      rw [diff_add]
      exact (ih _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (ih _ _) (ih _ _)) hp)
    change avg (fun h => moment d (diff h (f+g))) ≤ _
    apply (avg_mono ht).trans
    simp only [avg_mul,avg_add]
    have hf : (avg fun h => moment d (diff h f)) = moment (d+1) f := rfl
    have hg : (avg fun h => moment d (diff h g)) = moment (d+1) g := rfl
    rw [hf,hg,factor]
    have ha := mul_le_mul_of_nonneg_left (mixed d f g) (sq_nonneg (factor d))
    have hb := mul_le_mul_of_nonneg_left (mixed d g f) (sq_nonneg (factor d))
    linarith only [ha,hb]

theorem moment_neg (d : ℕ) (f : X → ℂ) : moment d (-f) = moment d f := by
  cases d with
  | zero =>
    have he : cmean (-f) = -cmean f := by
      simp only [cmean,Pi.neg_apply,Finset.sum_neg_distrib,div_eq_mul_inv,neg_mul]
    rw [moment,moment,he,norm_neg]
  | succ d =>
    have he (h : X) : diff h (-f) = diff h f := by funext x; simp [diff]
    simp only [moment,he]

theorem three_terms (d : ℕ) (f g h : X → ℂ) :
    moment d (f + (g-h)) ≤ (factor d)^2 * (moment d f + moment d g + moment d h) := by
  rw [sub_eq_add_neg]
  apply (moment_add _ _ _).trans
  have hu := moment_add d g (-h)
  rw [moment_neg] at hu
  have hv := mul_le_mul_of_nonneg_left (factor_ge d) (Scale.moment_nn d f)
  rw [mul_one] at hv
  exact (mul_le_mul_of_nonneg_left (add_le_add hv hu) (factor_pos d).le).trans_eq (by ring)

end Pythagorean.Cube.FH
