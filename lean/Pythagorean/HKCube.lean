import Pythagorean.HKMoment

/-!
# A complex multilinear version of the recursive moment
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {X : Type} [AddCommGroup X] [Fintype X]

def cube : ℕ → (X → ℂ) → ℂ
  | 0, f => cmean f
  | n+1, f => cmean fun h => cube n (diff h f)

theorem cube_one (f : X → ℂ) : cube 1 f = (moment 0 f : ℂ) := by
  change cmean (fun h => cmean (diff h f)) = _
  exact diff_mean f

omit [AddCommGroup X] in
theorem mean_cast (f : X → ℝ) : cmean (fun x => (f x:ℂ)) = (avg f : ℂ) := by
  simp only [avg,cmean,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]

theorem cube_moment (d : ℕ) (f : X → ℂ) : cube (d+1) f = (moment d f : ℂ) := by
  induction d generalizing f with
  | zero => exact cube_one f
  | succ d ih =>
    change cmean (fun h => cube (d+1) (diff h f)) = (moment (d+1) f : ℂ)
    simp_rw [ih]
    exact mean_cast _

end Pythagorean.Cube.Scale
