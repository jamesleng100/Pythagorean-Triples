import Pythagorean.ShiftTest

/-!
# Correcting the shift by a gcd preserves exact prime identities
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

variable {I : Type} [Fintype I] [Nonempty I]

theorem gcd_step {p n A : ℕ} (hp : p.Prime) (hd : p ∣ A) (hn : ¬p ∣ n) :
    Nat.gcd (p*n) A = p * Nat.gcd n A := by
  obtain ⟨a,rfl⟩ := hd
  rw [Nat.gcd_mul_left]
  congr 1
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  have h : Nat.Coprime (Nat.gcd n (p*a)) p := (hp.coprime_iff_not_dvd.mpr
    (fun h => hn (h.trans (Nat.gcd_dvd_left _ _)))).symm
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (h.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _))

def repair (A : ℕ) (b : I → ℕ) (χ : D →* Circle) (n : ℕ) : ℂ :=
  (raw χ n - cmean fun i => raw χ (n - Nat.gcd n A * b i)) / 2

theorem repair_rule {A p : ℕ} (hp : p.Prime) (hd : p ∣ A) (b : I → ℕ) (χ : D →* Circle) :
    Rule (repair A b χ) p := by
  refine ⟨phaseAt χ p,(Circle.norm_coe _).le,fun n hn h => ?_⟩
  simp only [repair,gcd_step hp hd h,mul_assoc,← Nat.mul_sub_left_distrib,
    multiplication χ hp.pos,Sieve.mean_mul]
  ring

theorem repair_small (A : ℕ) (b : I → ℕ) (χ : D →* Circle) (n : ℕ) :
    ‖repair A b χ n‖ ≤ 1 := by
  rw [repair,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (norm_sub_le _ _).trans ((add_le_add (raw_bound χ n)
    (Sieve.mean_bound fun i => raw_bound χ _)).trans_eq (by norm_num))

end Shift
end Pythagorean.Cube

