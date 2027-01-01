import Pythagorean.JointModels
import Pythagorean.JointConditional

/-!
# Comparison of the conditional average with the middle prime product
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Concentration

theorem product_chord (a b c d : Circle) :
    ‖(a:ℂ)*b - (c:ℂ)*d‖ ≤ ‖(a:ℂ) - c‖ + ‖(b:ℂ) - d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((c:ℂ)*b) _).trans_eq ?_
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul,mul_one]

variable (i : Five)

theorem two_errors {f g : Param → Circle} {a b : Phase} {ε : ℝ}
    (ho : ∀ x y, ‖(a i (refresh i x y):ℂ) - a i x‖ ≤ ε)
    (x : Sample i) :
    ‖cmean (fun y => (f (shape i (refresh i x y)):ℂ) * g (shape i (refresh i x y))) -
      cmean (fun y => (a i x:ℂ) * b i (refresh i x y))‖ ≤
      avg (fun y => ‖(f (shape i (refresh i x y)):ℂ) - a i (refresh i x y)‖) +
      avg (fun y => ‖(g (shape i (refresh i x y)):ℂ) - b i (refresh i x y)‖) + ε := by
  rw [← mean_sub,← avg_add]
  refine (Cube.norm_mean _).trans ?_
  rw [← avg_const (I := Sample i) ε,← avg_add]
  refine avg_mono fun y => (product_chord _ _ _ _).trans ?_
  rw [add_right_comm]
  exact add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ (a i (refresh i x y):ℂ) _).trans
    (add_le_add le_rfl (ho x y))) le_rfl

set_option maxHeartbeats 800000 in
theorem middle_size (x : Sample i) (a : Circle) (δ : D →* Circle) (w : Five → Circle) :
    ‖cmean (fun y => (a:ℂ) * high δ w i (refresh i x y))‖ =
      ‖cmean ((pool i).middle (primeValues δ))‖ := by
  simp only [middle_refresh,mean_mul,norm_mul,Circle.norm_coe,one_mul]
  rw [mean_prod]
  simp only [mean_const]
  rw [mean_prod (I := Angle i.1) (J := (pool i).Draw)]
  change ‖cmean (fun _ : Angle i.1 => cmean ((pool i).middle (primeValues δ)))‖ = _
  rw [mean_const]

theorem conditional_comparison (χ ψ δ : D →* Circle) (a : Phase) (w : Five → Circle)
    {ε : ℝ} (ho : ∀ x y, ‖(a i (refresh i x y):ℂ) - a i x‖ ≤ ε) :
    conditional i (test χ ψ) ≤
      mismatch (fun p => χ (legOne p)) a i +
      mismatch (fun p => ψ (legTwo p)) (high δ w) i + ε +
      ‖cmean ((pool i).middle (primeValues δ))‖ := by
  have hh (x : Sample i) := (norm_le_norm_sub_add
    (cmean fun y => test χ ψ (shape i (refresh i x y)))
    (cmean fun y => (a i x:ℂ) * high δ w i (refresh i x y))).trans
      (add_le_add (two_errors i (f := fun p => χ (legOne p)) (g := fun p => ψ (legTwo p))
        (b := high δ w) ho x) (middle_size i x (a i x) δ w).le)
  refine (avg_mono hh).trans_eq ?_
  simp only [avg_add,avg_const,mismatch]
  rw [refresh_avg i (fun x => ‖(χ (legOne (shape i x)):ℂ) - a i x‖),
    refresh_avg i (fun x => ‖(ψ (legTwo (shape i x)):ℂ) - high δ w i x‖)]

end Pythagorean.Joint

