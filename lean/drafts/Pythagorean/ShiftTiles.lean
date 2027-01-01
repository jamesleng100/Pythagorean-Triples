import Pythagorean.ShiftQuiet
import Pythagorean.ShiftPool

/-!
# Mixtures of triangular distributions supported on common multiples
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

abbrev Tile (L : ℕ) := Fin L × Fin L

def step (d L : ℕ) (t : Tile L) := d * (t.1.val + t.2.val)

variable {δ : ℝ} {A L D₀ : ℕ}

namespace Pool

variable (P : Pool)

def tiles (A L : ℕ) (x : P.I × Tile L) := step (A * P.v x.1) L x.2

theorem stable (hg : P.good (Icc 1 A) δ) (hL : 0 < L) :
    Stable A (P.tiles A L) δ := by
  letI : NeZero L := ⟨hL.ne'⟩
  intro a ha f hf
  rw [Sieve.mean_prod,Sieve.mean_prod (I := P.I) (J := Tile L)
    (fun i => f (P.tiles A L i))]
  rw [exchange (fun i t => f (a * P.tiles A L (i,t))),
      exchange (fun i t => f (P.tiles A L (i,t))),← Sieve.mean_sub]
  refine Sieve.mean_bound fun t => ?_
  have hh := hg a ha (fun n => f (step (A*n) L t)) (fun _ => hf _)
  simpa only [tiles,step,mul_assoc,mul_left_comm A a] using hh

theorem multiple {q : ℕ} (hd : q ∣ A) (x : P.I × Tile L) : q ∣ P.tiles A L x :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

theorem height (hD : ∀ i, P.v i ≤ D₀) (A : ℕ) (x : P.I × Tile L) :
    P.tiles A L x ≤ (2*(A*D₀))*L := by
  rw [tiles,step,show 2*(A*D₀)*L = A*D₀*(L+L) by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hD _))
    (Nat.add_le_add x.2.1.isLt.le x.2.2.isLt.le)

end Pool

end Shift
end Pythagorean.Cube

