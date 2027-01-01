import Pythagorean.CubeStructure

/-!
# The fixed-prime inverse theorem required for the cyclic estimate
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

/-- At primes in a bounded range the equality is needed only on the coprime inputs. -/
def Rule (f : ℕ → ℂ) (p : ℕ) : Prop :=
  ∃ w : ℂ, ‖w‖ ≤ 1 ∧ ∀ n : ℕ, 0 < n → ¬ p ∣ n → f (p*n) = w * f n

/-- The test is on an arbitrary interval, in one residue of a bounded modulus. -/
def Quiet (f : ℕ → ℂ) (l m q : ℕ) (b : ℝ) : Prop :=
  ∀ a v, l ≤ a → a ≤ v → v ≤ l+m → ∀ t < q,
    ‖∑ n ∈ Ico a v with n % q = t, f n‖ ≤ b

def boxed (N M : ℕ) (f : ℕ → ℂ) (x : ZMod M) : ℂ :=
  if x.val ∈ Icc 1 N then f x.val else 0

/-- Cyclic formulation of the interval test. This version uses the original ambient
modulus. It suffices to split the interval into three pieces shorter than half a cycle. -/
def Test : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 0 < Q ∧
    ∀ N M : ℕ, ∀ [Fact M.Prime], Q ≤ N → N < M →
      ∀ f : ℕ → ℂ, (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      (∀ p : ℕ, p.Prime → p ≤ Q → Rule f p) →
      (∀ q : ℕ, 0 < q → q ≤ Q → Quiet f 1 N q ((Q:ℝ)⁻¹*N)) →
      moment d (boxed N M f) ≤ ε

def raw (χ : D →* Circle) (n : ℕ) : ℂ := if 0 < n then phaseAt χ n else 0

theorem multiplication (χ : D →* Circle) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    raw χ (p*n) = phaseAt χ p * raw χ n := by
  by_cases hn : 0 < n
  · simp only [raw,if_pos hn,if_pos (mul_pos hp hn),phaseAt,posNat_mul hp hn,map_mul,
      Circle.coe_mul]
  simp [raw, Nat.eq_zero_of_not_pos hn]

theorem rule_phase (χ : D →* Circle) {p : ℕ} (hp : p.Prime) : Rule (raw χ) p :=
  ⟨phaseAt χ p,(Circle.norm_coe _).le,fun n _ _ => multiplication χ hp.pos n⟩

theorem raw_bound (χ : D →* Circle) (n : ℕ) : ‖raw χ n‖ ≤ 1 := by
  by_cases hn : 0 < n
  · rw [raw,if_pos hn]
    exact (Circle.norm_coe _).le
  simp [raw,hn]

end Shift
end Pythagorean.Cube

