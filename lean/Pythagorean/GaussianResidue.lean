import Pythagorean.GaussianRotation
import Pythagorean.Covariance

/-!
# Divisibility by one or two rotations on the square of inputs
-/

noncomputable section

namespace Pythagorean.Gaussian

open Concentration Finset
open scoped Classical

variable {p q N : ℕ}

def plain : Grid := ⟨1,0,by decide,0,0,le_rfl⟩

def point (x : Grid.Square N) : Lattice := (x.1.val,x.2.val)

def location (p : Param) : Lattice := (p.m,p.n)

namespace Turn

variable (t : Turn p)

def test (N : ℕ) (w : Pair p) :=
  t.onLine (w.1-((N:ZMod p)+3),w.2-1)

def dividesAt (x : Grid.Square N) := flag (∃ w, t.apply w = point x)

theorem test_at (x : Grid.Square N) :
    flag (t.test N (reduction plain p x)) = t.dividesAt x := by
  rw [dividesAt,← t.divides,test]
  congr 2
  ext <;> simp [Turn.red,point,reduction,plain,Grid.m,Grid.n] <;> ring

theorem line_density [NeZero p] (N : ℕ) :
    avg (fun w => flag (t.test N w)) = 1 / (p:ℝ) := by
  have : Fact p.Prime := ⟨t.prime⟩
  rw [avg_prod]
  refine (avg_congr (g := fun _ : ZMod p => 1/(p:ℝ)) ?_).trans (avg_const _)
  intro i
  let y := ((t.b:ZMod p) * (i - ((N:ZMod p)+3))) / t.a + 1
  have he (j : ZMod p) : t.test N (i,j) ↔ j = y := by
    unfold test onLine y
    dsimp only
    rw [mul_comm (t.a:ZMod p),← eq_div_iff t.nonzero,sub_eq_iff_eq_add]
  simp [avg,flag,he,ZMod.card]

theorem single (hd : p ≤ N+1) :
    |avg (fun x : Grid.Square N => t.dividesAt x) - 1/(p:ℝ)| ≤ 3 * (p:ℝ)/(N+1) := by
  have : Fact p.Prime := ⟨t.prime⟩
  simpa only [t.line_density,t.test_at] using
    residue_estimate plain (by simp [plain] : p.Coprime plain.Q) hd (t.test N)

theorem joint (u : Turn q) (hne : p ≠ q) (hd : p*q ≤ N+1) :
    |avg (fun x : Grid.Square N => t.dividesAt x * u.dividesAt x) -
      (1/(p:ℝ)) * (1/(q:ℝ))| ≤ 3 * (↑(p*q):ℝ)/(N+1) := by
  have : Fact p.Prime := ⟨t.prime⟩
  have : Fact q.Prime := ⟨u.prime⟩
  simpa only [t.line_density,u.line_density,t.test_at,u.test_at] using
    joint_estimate plain ((Nat.coprime_primes t.prime u.prime).mpr hne)
      (by simp [plain]) hd (t.test N) (u.test N)

end Turn

end Pythagorean.Gaussian

