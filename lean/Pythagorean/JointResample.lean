import Pythagorean.DrawExchange
import Pythagorean.CubeAverage
import Pythagorean.Stripped
import Pythagorean.BoxWeights

/-!
# Conditional averaging on the five-parameter boxes

Keep the angle and the coordinates at primes up to R. Resample all
other prime coordinates and the two indices in the final square.
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Concentration

abbrev pool (i : Five) := levels i.2.1 i.2.2.1 i.2.2.2.1
abbrev Sample (i : Five) := (pool i).Sample (Angle i.1) i.2.2.2.2

def shape (i : Five) (x : Sample i) : Param :=
  (pool i).point (offset i.1) (i.1+1) (ordered i.1) x

def refresh (i : Five) (x y : Sample i) : Sample i :=
  (((pool i).swapHigh x y).1,y.2)

variable (i : Five)

theorem restore (x y : Sample i) :
    refresh i (refresh i x y) (refresh i y x) = x :=
  Prod.ext (congrArg Prod.fst ((pool i).restore x y)) rfl

def turn : Sample i × Sample i ≃ Sample i × Sample i :=
  ⟨fun z => (refresh i z.1 z.2,refresh i z.2 z.1),
   fun z => (refresh i z.1 z.2,refresh i z.2 z.1),
   fun z => Prod.ext (restore i z.1 z.2) (restore i z.2 z.1),
   fun z => Prod.ext (restore i z.1 z.2) (restore i z.2 z.1)⟩

theorem refresh_avg (f : Sample i → ℝ) :
    avg (fun x => avg (fun y => f (refresh i x y))) = avg f := by
  have h := avg_equiv (turn i) (fun x => f x.1)
  rw [avg_prod (I := Sample i) (J := Sample i),avg_prod (I := Sample i) (J := Sample i)] at h
  simp only [avg_const] at h
  exact h

theorem refresh_cmean (f : Sample i → ℂ) :
    cmean (fun x => cmean (fun y => f (refresh i x y))) = cmean f := by
  have h : cmean (fun x => f ((turn i) x).1) =
      cmean (fun x : Sample i × Sample i => f x.1) := by
    rw [cmean,cmean]
    exact congrArg (· / (Fintype.card (Sample i × Sample i) : ℂ))
      (Equiv.sum_comp (turn i) (fun x => f x.1))
  rw [mean_prod (I := Sample i) (J := Sample i),mean_prod (I := Sample i) (J := Sample i)] at h
  simp only [mean_const] at h
  exact h

theorem refresh_low (x y : Sample i) (χ : D →* Circle) :
    (pool i).lowProduct (refresh i x y).1.2 χ = (pool i).lowProduct x.1.2 χ :=
  (pool i).low_swap χ x y

theorem refresh_middle (x y : Sample i) (δ : ℕ → Circle) :
    (pool i).middle δ (refresh i x y).1.2 = (pool i).middle δ y.1.2 := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.val ≤ (pool i).R
  · have h : ¬ ((pool i).R < p.val ∧ p.val ≤ (pool i).K) := fun e => e.1.not_ge hp
    simp only [Scales.contribution,if_neg h]
  simp only [refresh,Scales.swapHigh,if_neg hp]

theorem shape_mean (f : Param → ℝ) :
    avg (fun x => f (shape i x)) = (weights i).mean f :=
  (Weights.sample_mean (shape i) f).symm

end Pythagorean.Joint

