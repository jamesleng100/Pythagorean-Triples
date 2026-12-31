import Mathlib

/-!
# Evaluation at a principal unit

At a nilpotent perturbation of one, any polynomial nonzero at one
evaluates to a unit. Strip linear factors only as long as needed.
-/

noncomputable section

namespace Pythagorean.Principal

open Polynomial

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {g : R} {P : K[X]}

theorem unit_aeval (hg : IsNilpotent (g - 1)) (hp : P.eval 1 ≠ 0) :
    IsUnit (aeval g P) := by
  have hh : g - 1 ∣ aeval g P - algebraMap K R (P.eval 1) := by
    have h := map_dvd (aeval g) (X_sub_C_dvd_sub_C_eval (p := P) (a := (1:K)))
    simpa only [map_sub,aeval_C,aeval_X,map_one] using h
  obtain ⟨x,hx⟩ := hh
  have hu := (isUnit_iff_ne_zero.mpr hp).map (algebraMap K R)
  have hn : IsNilpotent ((g-1)*x) := by
    obtain ⟨n,he⟩ := hg
    exact ⟨n,by rw [mul_pow,he,zero_mul]⟩
  rw [sub_eq_iff_eq_add.mp hx]
  exact hn.isUnit_add_right_of_commute hu (Commute.all _ _)

theorem eval_power_dvd (hg : IsNilpotent (g-1)) (q : ℕ)
    (hp : ¬ (X-1 : K[X])^q ∣ P) :
    aeval g P ∣ (g-1)^q := by
  induction q generalizing P with
  | zero => exact (hp (by simp)).elim
  | succ n ih =>
    by_cases he : P.eval 1 = 0
    · have hd : (X-1 : K[X]) ∣ P := by
        simpa only [map_one] using (dvd_iff_isRoot.mpr (show IsRoot P 1 from he))
      obtain ⟨Q,rfl⟩ := hd
      have ht : ¬ (X-1 : K[X])^n ∣ Q :=
        fun h => hp (by rw [pow_succ']; exact mul_dvd_mul dvd_rfl h)
      rw [map_mul,map_sub,aeval_X,map_one,pow_succ']
      exact mul_dvd_mul dvd_rfl (ih ht)
    obtain ⟨u,hu⟩ := unit_aeval hg he
    refine ⟨(↑u⁻¹ : R) * (g-1)^(n+1),?_⟩
    rw [← hu,← mul_assoc,Units.mul_inv,one_mul]

end Pythagorean.Principal

