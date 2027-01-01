import Pythagorean.HKHierarchy
import Pythagorean.HKStretch
import Pythagorean.HKPolynomial

/-!
# Symbols of phases modulo the preceding factor
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} (ha : Algebra S d)

def localGroup : Subgroup S.Ph where
  carrier := {p | Lower d p}
  one_mem' := Lower.one
  inv_mem' := fun hp => Lower.inv hp
  mul_mem' := fun hp hq => Lower.mul hp hq ha

abbrev Symbol := Additive (S.Ph ⧸ localGroup ha)

def symbol (p : S.Ph) : Symbol ha := Additive.ofMul (QuotientGroup.mk' (localGroup ha) p)

theorem symbol_mul (p q : S.Ph) : symbol ha (p*q) = symbol ha p + symbol ha q := by
  unfold symbol
  rw [map_mul]
  rfl

theorem symbol_div (p q : S.Ph) : symbol ha (p/q) = symbol ha p - symbol ha q := by
  unfold symbol
  rw [map_div]
  rfl

theorem symbol_zero (p : S.Ph) : symbol ha p = 0 ↔ Lower d p :=
  QuotientGroup.eq_one_iff _

theorem symbol_eq (p q : S.Ph) : symbol ha p = symbol ha q ↔ Lower d (p/q) := by
  rw [← symbol_zero ha, symbol_div,sub_eq_zero]

theorem symbol_translate {p : S.Ph} (hp : Character d p) (x : S.Vec) (a : ℕ) :
    symbol ha (stretch a (translatePh x p)) = symbol ha (stretch a p) := by
  rw [symbol_eq]
  exact (hp x).stretch a

theorem symbol_collision {p : S.Ph} (hn : ¬ Lower d p)
    (he : ∀ a, Poly.diff (d+2) (fun m => symbol ha (stretch m p)) a = 0)
    {m n : ℕ} (hm : m < n) : ¬ Lower d (stretch m p / stretch n p) := by
  intro hc
  have h₀ : symbol ha (stretch 0 p) = 0 := by
    rw [symbol_zero,stretch_zero]
    exact Lower.constant _
  have hp (x : ℕ) : symbol ha (stretch (m*x) p) = symbol ha (stretch (n*x) p) := by
    rw [stretch_mul,stretch_mul,symbol_eq]
    exact hc.stretch x
  obtain ⟨a,h₁,h₂⟩ := Poly.repetition (d+1) (fun m => symbol ha (stretch m p)) h₀ he hm hp
  exact hn ((lower_iff_stretch h₁).mp ((symbol_zero ha _).mp h₂))

end Pythagorean.Cube.Scale
