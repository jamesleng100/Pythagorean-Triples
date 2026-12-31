import Pythagorean.CubeStructure

/-!
# Common-kernel estimates for a phase minus a constant

The supplied Gowers control is used separately on each of the two phases.
-/

noncomputable section

namespace Pythagorean.Cube

open Finset Sieve

def center (χ : D →* Circle) (c : ℂ) (n : ℕ) :=
  (phaseAt χ n - c * phaseAt 1 n) / 2

theorem center_bound {c : ℂ} (hc : ‖c‖ ≤ 1) (χ : D →* Circle) (n : ℕ) :
    ‖center χ c n‖ ≤ 1 := by
  rw [center,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,phaseAt,phaseAt,Circle.norm_coe,Circle.norm_coe,mul_one]
  linarith

theorem smooth_center {M : ℕ} (N : ℕ) (K : ZMod M → ℂ) (χ : D →* Circle)
    (c : ℂ) (x : ZMod M) :
    smooth N K (phaseAt χ) x - c * smooth N K (phaseAt 1) x =
      2 * smooth N K (center χ c) x := by
  simp only [smooth,← mul_div_assoc,← sub_div,mul_sum]
  refine congrArg (· / (M:ℂ)) ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold center; ring

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    {L : X →+ Y} {w : Y →+ X} {g : X → ℂ} {d : ℕ} {ε R : ℝ}

def test (L : X →+ Y) (g : X → ℂ) (f : Y → ℂ) := cmean fun x => f (L x)*g x

theorem transverse_error (hw : ∀ t, L (w t) = t) (hg : Factors L d g)
    (he : 0 < ε) {f s : Y → ℂ} (h : moment d (f-s) ≤ ε^(2^(d+1))) :
    ‖test L g f - test L g s‖ ≤ ε := by
  have hu : ‖test L g (f-s)‖ ≤ ε := by
    by_contra! ht
    exact ((von_neumann hw hg (f-s)).trans h).not_gt
      (pow_lt_pow_left₀ ht he.le (by positivity))
  simpa only [test,Pi.sub_apply,sub_mul,mean_sub] using hu

theorem pair_control (hw : ∀ t, L (w t) = t) (hg : Factors L d g)
    (he : 0 < ε) {f s f' s' : Y → ℂ} (h : moment d (f-s) ≤ ε^(2^(d+1)))
    (h' : moment d (f'-s') ≤ ε^(2^(d+1))) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (hs : ∀ x, ‖s x - c * s' x‖ ≤ 2*R) :
    ‖test L g f - c * test L g f'‖ ≤ 2 * (ε + R) := by
  have hu : ‖test L g s - c * test L g s'‖ ≤ 2*R := by
    rw [test,test,← mean_mul,← mean_sub]
    apply mean_bound
    intro x
    rw [← mul_assoc,← sub_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hg.bounded x)).trans (hs _)
  have hv : ‖c * test L g s' - c * test L g f'‖ ≤ ε := by
    rw [← mul_sub,norm_mul,norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (transverse_error hw hg he h')
  refine (norm_sub_le_norm_sub_add_norm_sub _ (test L g s) _).trans ?_
  refine (add_le_add (transverse_error hw hg he h)
    (norm_sub_le_norm_sub_add_norm_sub _ (c * test L g s') _)).trans ?_
  linarith

end Pythagorean.Cube

