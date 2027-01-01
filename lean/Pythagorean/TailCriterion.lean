import Pythagorean.GridTail
import Pythagorean.GridAperiodic

/-!
# Tail concentration for all five successive limits

The center is independent of the residue and of the real offset, so
the finite mixture does not affect the estimate.
-/

noncomputable section

namespace Pythagorean

open Sieve Filter Successive Labels
open scoped Topology

namespace Concentration

def sideResidual (side : ShapeForm) (χ : D →* Circle) (Y : ℕ) (a : Param) : Circle :=
  stripped χ Y (side.value a) / stripped χ Y a.third

def ratioCenter (side : ShapeForm) (χ : D →* Circle) (Y N : ℕ) :=
  Circle.exp (side.center (angle χ) Y N) /
    Circle.exp (ShapeForm.norm.center (angle χ) Y N)

def ratioError (side : ShapeForm) (χ : D →* Circle) (Y N : ℕ) (a : Param) :=
  ‖(sideResidual side χ Y a : ℂ) - (ratioCenter side χ Y N : ℂ)‖

variable {I : Type} [Fintype I] [Nonempty I]

theorem mixture_mean (g : I → Grid) (N : ℕ) (f : Param → ℝ) :
    (Grid.mixture g N).mean f = avg (fun i => avg fun x : Grid.Square N => f ((g i).shape x)) := by
  rw [Grid.mixture,Weights.sample_mean]
  exact avg_prod (fun t : I × Grid.Square N => f ((g t.1).shape t.2))

theorem mixture_error (side : ShapeForm) (χ : D →* Circle) {Y : ℕ} (g : I → Grid) {ε : ℝ}
    (h : ∀ i, ∀ᶠ N in atTop,
      ∀ f : ShapeForm, avg (fun x : Grid.Square N => f.error χ (g i) Y x) ≤ ε) :
    ∀ᶠ N in atTop, (Grid.mixture g N).mean (ratioError side χ Y N) ≤ ε+ε := by
  filter_upwards [eventually_all.mpr h] with N hn
  rw [mixture_mean]
  apply avg_le
  intro i
  have he (x : Grid.Square N) : ratioError side χ Y N ((g i).shape x) ≤
      side.error χ (g i) Y x + ShapeForm.norm.error χ (g i) Y x :=
    ratio_chord (stripped χ Y (side.value ((g i).shape x))) (stripped χ Y ((g i).shape x).third)
      (Circle.exp (side.center (angle χ) Y N)) (Circle.exp (ShapeForm.norm.center (angle χ) Y N))
  refine (avg_mono he).trans ?_
  rw [avg_add]
  exact add_le_add (hn i side) (hn i .norm)

end Concentration

open Concentration

theorem Sieve.side_tails (side : ShapeForm) (χ : D →* Circle) (h : SmallDiscrepancy χ) :
    ∃ z : Five → Circle, Tendsto (fun i => (weights i).mean fun a =>
      ‖(sideResidual side χ (cutoff i) a : ℂ) - (z i:ℂ)‖) five (𝓝 0) := by
  refine ⟨fun i => ratioCenter side χ (cutoff i) i.2.2.2.2,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,hB⟩ := error_small h (by positivity : 0 < ε/4)
  apply eventually_curry_iff.mpr
  filter_upwards with l
  apply eventually_curry_iff.mpr
  filter_upwards with r
  apply eventually_curry_iff.mpr
  filter_upwards with k
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop B] with y hy
  let s := levels r k y
  have hs : B ≤ s.Y := by unfold s levels; dsimp only; omega
  let g := fun z : Angle l × s.Draw => s.grid z.2 (offset l z.1) (l+1) (ordered l z.1)
  have hm := mixture_error side χ g (fun i => hB s.Y hs (g i) rfl)
  filter_upwards [hm] with N hn
  change dist ((Grid.mixture g N).mean (ratioError side χ s.Y N)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((Grid.mixture g N).mean_nonneg
    (f := ratioError side χ s.Y N) (fun p => norm_nonneg _))]
  exact hn.trans_lt (by linarith)

theorem Sieve.tail_estimate : TailEstimate :=
  fun χ h => side_tails .split χ h

theorem partitionRegular_of_grid_cancellation {P : Ultrafilter Five} {w : ℕ → Weights}
    (hp : (P : Filter Five) ≤ five) (ha : FixedGridCancellation)
    (h₁ : PrimeFieldProblem weights P) (h₂ : RationalFieldProblem weights P)
    (hr : RepresentationProblem w weights P) : PartitionRegular :=
  partitionRegular_of_grid_inputs hp tail_estimate ha h₁ h₂ hr

end Pythagorean
