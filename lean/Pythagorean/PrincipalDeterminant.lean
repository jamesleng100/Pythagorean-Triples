import Pythagorean.PrincipalEvaluate
import Pythagorean.PrincipalRemainder

/-!
# The polynomial determinant at a lift of a local generator
-/

noncomputable section

namespace Pythagorean.Principal

open Polynomial Equiv
open scoped Classical

variable {I R : Type} [Fintype I] [CommRing R]

def score (a : I → I → ℕ) (σ : Perm I) := ∑ i, a (σ i) i

def powerMatrix (g : R) (a : I → I → ℕ) : Matrix I I R := fun i j => g^(a i j)

def parity (K : Type) [Field K] (σ : Perm I) : K := ((Perm.sign σ : ℤ) : K)

theorem eval_det {K : Type} [Field K] [Algebra K R] (g : R) (a : I → I → ℕ) :
    aeval g (sumPower (parity K) (score a)) = (powerMatrix g a).det := by
  rw [sumPower,map_sum,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [map_mul,map_pow,aeval_X,parity,map_intCast,score,Finset.prod_pow_eq_pow_sum,
    powerMatrix]

theorem det_dvd {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R]
    {g : R} (hg : IsNilpotent (g-1)) (b : ℕ) (a : I → I → ℕ)
    (hs : ∀ σ, score a 1 % (p^b) = score a σ % (p^b) → 1 = σ) :
    (powerMatrix g a).det ∣ g^(p^b)-1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hi : parity (ZMod p) (1 : Perm I) ≠ 0 := by simp [parity]
  have h₁ := unique_power (pow_pos hp b) (1 : Perm I) hi hs
  have h₂ : (X - 1 : (ZMod p)[X]) ^ (p^b) = X^(p^b)-1 := by
    rw [sub_pow_char_pow_of_commute p b (Commute.one_right _),one_pow]
  rw [← h₂] at h₁
  have h₃ := eval_power_dvd hg _ h₁
  have hh : (g-1)^(p^b) = g^(p^b)-1 := by
    simpa only [map_sub,map_pow,map_one,aeval_X] using congrArg (aeval g) h₂
  rwa [eval_det,hh] at h₃

end Pythagorean.Principal

