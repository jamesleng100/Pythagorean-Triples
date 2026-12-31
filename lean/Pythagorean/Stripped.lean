import Pythagorean.BlockValues
import Pythagorean.MiddleMean
import Pythagorean.ArithRelation

/-!
# Separating the low prime factors from the remaining character
-/

noncomputable section

namespace Pythagorean.Sieve

open Finset

def truncation (χ : D →* Circle) (Y n : ℕ) : Circle :=
  ∏ p : AtPrime Y, χ (posNat p.val) ^ n.factorization p.val

def stripped (χ : D →* Circle) (Y n : ℕ) : Circle :=
  χ (posNat n) / truncation χ Y n

def residual (χ : D →* Circle) (Y : ℕ) (a : Param) : Circle :=
  stripped χ Y a.second / stripped χ Y a.third

def primeValues (χ : D →* Circle) (p : ℕ) := χ (posNat p)

namespace Scales

variable (s : Scales) (z : s.Draw) {A B : ℕ} (ho : B ≤ A)
  {N} (x : Grid.Square N) (χ : D →* Circle)

theorem truncation_second :
    truncation χ s.Y ((s.grid z A B ho).shape x).second =
      ∏ p, s.contribution (primeValues χ) p (z p) := by
  refine prod_congr rfl fun p _ => ?_
  rw [s.second_order z p ho x,contribution]
  by_cases hp : s.R < p.val ∧ p.val ≤ s.K
  · have h₂ : p.val ≠ 2 := by have := s.low; omega
    rw [if_pos hp,if_pos hp,exponent,if_neg h₂,primeValues]
    congr 1
    omega
  rw [if_neg hp,if_neg hp,pow_zero]

theorem truncation_third : truncation χ s.Y ((s.grid z A B ho).shape x).third = 1 := by
  exact prod_eq_one fun p _ => by rw [s.third_order z p ho x,pow_zero]

theorem middle_eq (δ : ℕ → Circle) :
    s.middle δ z = ((∏ p, s.contribution δ p (z p) : Circle) : ℂ) :=
  (map_prod Circle.coeHom _ _).symm

theorem ratio_identity :
    let a := (s.grid z A B ho).shape x
    (χ (legTwo a) : ℂ) = s.middle (primeValues χ) z * (residual χ s.Y a : ℂ) := by
  dsimp only
  rw [middle_eq,residual,stripped,stripped,truncation_second,truncation_third,div_one,
    legTwo,map_div,← Circle.coe_mul]
  apply congrArg (fun t : Circle => (t:ℂ))
  rw [← mul_div_assoc,mul_comm (∏ p, s.contribution (primeValues χ) p (z p)),div_mul_cancel]

end Scales

end Pythagorean.Sieve
