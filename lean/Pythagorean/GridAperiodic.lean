import Pythagorean.Pretence

/-!
# Aperiodic cancellation is used on each fixed rectangle, without any uniformity
-/

noncomputable section

namespace Pythagorean

open Filter Successive Labels
open scoped Topology Classical

namespace Sieve

def FixedGridCancellation : Prop :=
  ∀ χ : D →* Circle, ¬Pretends χ → ∀ g : Grid,
    Tendsto (fun n => cmean fun x : Grid.Square n => (χ (legTwo (g.shape x)):ℂ)) atTop (𝓝 0)

theorem fixed_grid_mean {I : Type} [Fintype I] [Nonempty I]
    (g : I → Grid) (f : Param → ℂ)
    (h : ∀ i, Tendsto (fun n => cmean fun x : Grid.Square n => f ((g i).shape x))
      atTop (𝓝 0)) :
    Tendsto (fun n => (Grid.mixture g n).complex f) atTop (𝓝 0) := by
  have hh := (tendsto_finsetSum Finset.univ fun i _ => h i).div_const (Fintype.card I:ℂ)
  rw [Finset.sum_const_zero,zero_div] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Grid.mixture]
  rw [Weights.complex_of_empirical,mean_prod]
  rfl

theorem all_inner {I J : Type} {F : Filter I} {G : Filter J} {f : I × J → ℂ}
    (h : ∀ i, Tendsto (fun j => f (i,j)) G (𝓝 0)) :
    Tendsto f (F.curry G) (𝓝 0) :=
  Tendsto.curry (f := fun i j => f (i,j)) (Eventually.of_forall h)

theorem FixedGridCancellation.estimate (h : FixedGridCancellation) : AperiodicEstimate := by
  intro χ hn
  refine all_inner fun l => all_inner fun r => all_inner fun k => all_inner fun y => ?_
  exact fixed_grid_mean (fun z : Angle l × (levels r k y).Draw =>
    (levels r k y).grid z.2 (offset l z.1) (l+1) (ordered l z.1))
    (fun a => (χ (legTwo a):ℂ)) (fun _ => h χ hn _)

end Sieve

open Sieve

theorem partitionRegular_of_grid_inputs {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ht : TailEstimate) (ha : FixedGridCancellation)
    (h₁ : PrimeFieldProblem weights P) (h₂ : RationalFieldProblem weights P)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_scalar_inputs hp ht ha.estimate h₁ h₂ hr

end Pythagorean
