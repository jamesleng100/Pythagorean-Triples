import Pythagorean.HKAverage

/-!
# Distinct dilates of a nontrivial higher-order character are relatively orthogonal
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {p : S.Ph}

theorem Character.polynomial (hp : Character d p) (ha : Algebra S d) (a : ℕ) :
    Poly.diff (d+2) (fun m => symbol ha (stretch m p)) a = 0 := by
  let F : S.Table := fun i _ x => p i x
  have h : Profile ha F (fun m => symbol ha (stretch m p)) :=
    fun m x => symbol_translate ha hp x m
  exact h.trivial (d+2) a (fun i => moment (d+1) (val p i))
    (fun _ => moment_nn _ _) hp.nonnul (fun i _ => cube_moment (d+1) (val p i))

theorem Character.separate (hp : Character d p) (ha : Algebra S d) (hn : ¬ Lower d p)
    {m n : ℕ} (hm : m < n) : ¬ Lower d (stretch m p / stretch n p) :=
  symbol_collision ha hn (hp.polynomial ha) hm

theorem Character.uncorrelated (hp : Character (d+1) p)
    (ht : ∀ n, Algebra S n ∧ Detect S n) (hn : ¬ Lower (d+1) p)
    {m n : ℕ} (hm : m < n) : Null (d+1) (val (stretch m p / stretch n p)) := by
  have h : Character (d+1) (stretch m p / stretch n p) := by
    rw [div_eq_mul_inv]
    exact (hp.stretch m).mul (hp.stretch n).inv (ht _).1
  exact (h.low_or_null ht).resolve_left (hp.separate (ht _).1 hn hm)

end Pythagorean.Cube.Scale
