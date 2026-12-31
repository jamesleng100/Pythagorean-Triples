import Pythagorean.CubeFactors

/-!
# Generalized von Neumann bound

The quantity at index d is the Gowers U^{d+1} norm to the power
2^{d+1}. No real roots are needed.
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

def moment : ℕ → (Y → ℂ) → ℝ
  | 0, f => ‖cmean f‖^2
  | n+1, f => avg fun h => moment n (diff h f)

variable {L : X →+ Y} {w : Y →+ X}

theorem mean_pull (hw : ∀ t, L (w t) = t) (f : Y → ℂ) :
    cmean (fun x => f (L x)) = cmean f := by
  have he (x : X) : cmean (fun t => f (L (x+w t))) = cmean f := by
    simp only [map_add,hw]
    simpa only [add_comm (L x)] using translate f (L x)
  have ht (t : Y) : cmean (fun x => f (L (x+w t))) = cmean (fun x => f (L x)) :=
    translate (fun x => f (L x)) (w t)
  have h := exchange (fun x t => f (L (x+w t)))
  simp only [he,ht,Sieve.mean_const] at h
  exact h.symm

theorem von_neumann (hw : ∀ t, L (w t) = t) {d : ℕ} {g : X → ℂ} (h : Factors L d g)
    (f : Y → ℂ) :
    ‖cmean (fun x => f (L x) * g x)‖^(2^(d+1)) ≤ moment d f := by
  induction d generalizing f g with
  | zero =>
    cases h
    simp [mean_pull hw,moment]
  | succ n ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := h.view
    obtain ⟨hg,v,hv,ht⟩ := ha
    let F := fun x => f (L x) * b x
    have he : (fun x => f (L x) * (a*b) x) = (fun x => F x * a x) := by
      funext x
      simp only [F,Pi.mul_apply]
      ring
    rw [he,show (2:ℕ)^(n+1+1) = 2*2^(n+1) from pow_succ' _ _,pow_mul,moment]
    refine (pow_le_pow_left₀ (sq_nonneg _) (cauchy_step v F a hg ht) _).trans ?_
    refine (power_step (fun h => ‖cmean (diff (v h) F)‖) (n+1)).trans ?_
    apply avg_mono
    intro t
    have hd : diff (v t) F = fun x => diff t f (L x) * diff (v t) b x := by
      funext x
      simp only [diff,F,map_add,hv,map_mul]
      ring
    rw [hd]
    exact ih (hb.derivative _) (diff t f)

end Pythagorean.Cube

