import Pythagorean.HKMoment

/-!
# Conjugating the lower tests and allowing scalar phases
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

theorem conjugate_moment {X : Type} [AddCommGroup X] [Fintype X] (d : ℕ) (f : X → ℂ) :
    moment d (fun x => conj (f x)) = moment d f := by
  induction d generalizing f with
  | zero => rw [moment,moment,mean_conj,RCLike.norm_conj]
  | succ n ih =>
    rw [moment,moment]
    apply avg_congr
    intro h
    rw [← ih (diff h f)]
    exact congrArg (moment n) (funext fun x => by simp only [diff,map_mul])

def bar (f : S.Arr) : S.Arr := fun i x => conj (f i x)

variable {d : ℕ} {f : S.Arr} {p : S.Ph}

theorem Disk.conjugate (h : Disk f) : Disk (bar f) := by
  intro i x
  rw [bar,RCLike.norm_conj]
  exact h _ _

theorem Null.conjugate (h : Null d f) : Null d (bar f) := by
  exact (show Tendsto _ _ _ from h).congr' (Eventually.of_forall fun i =>
    (conjugate_moment d (f i)).symm)

theorem Silent.conjugate (h : Silent f) : Silent (bar f) := by
  rw [Silent,tendsto_zero_iff_norm_tendsto_zero] at *
  exact h.congr' (Eventually.of_forall fun i => by
    change ‖cmean (f i)‖ = ‖cmean (fun x => conj (f i x))‖
    rw [mean_conj,RCLike.norm_conj])

theorem Lower.inv (h : Lower d p) : Lower d p⁻¹ := by
  intro f hf hn
  have he : bar (bar f * val p) = f * val (p⁻¹) := by
    funext i x
    simp only [bar,Pi.mul_apply,map_mul,starRingEnd_self_apply,val_inv]
  rw [← he]
  exact (h _ hf.conjugate hn.conjugate).conjugate

theorem Lower.constant (z : ℕ → Circle) : Lower d (S := S) (fun i _ => z i) := by
  intro f hf hn
  refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hn.mean)
  change ‖cmean (fun x => f i x * (z i:ℂ))‖ ≤ ‖cmean (f i)‖
  rw [mean_mul_right,norm_mul,Circle.norm_coe,mul_one]

theorem Lower.one : Lower d (1 : S.Ph) :=
  Lower.constant (fun _ => 1)

theorem Silent.one_false : ¬ Silent (1 : S.Arr) := by
  intro h
  have ht : Tendsto (fun _ : ℕ => (1:ℂ)) S.U (𝓝 0) := by
    simpa only [Silent,Pi.one_def,Sieve.mean_const] using h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end Pythagorean.Cube.Scale

