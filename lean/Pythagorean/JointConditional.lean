import Pythagorean.JointResample
import Pythagorean.JointAperiodic

/-!
# A stronger, conditional form of the scalar cancellation estimate
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Successive Concentration Filter
open scoped Topology

def conditional (i : Five) (f : Param → ℂ) :=
  avg (fun x : Sample i => ‖cmean fun y => f (shape i (refresh i x y))‖)

theorem shape_complex (i : Five) (f : Param → ℂ) :
    cmean (fun x => f (shape i x)) = (weights i).complex f :=
  (Weights.complex_of_empirical (shape i) f).symm

theorem conditional_nonneg (i : Five) (f : Param → ℂ) : 0 ≤ conditional i f :=
  avg_nonneg fun _ => norm_nonneg _

theorem coarse_bound (i : Five) (f : Param → ℂ) : ‖(weights i).complex f‖ ≤ conditional i f := by
  rw [← shape_complex,← refresh_cmean i (fun x => f (shape i x))]
  exact Cube.norm_mean _

theorem aperiodic_conditional (hs : Cube.Structure) {χ ψ : D →* Circle}
    (ha : ¬ Pretends χ ∨ ¬ Pretends ψ) :
    Tendsto (fun i => conditional i (test χ ψ)) five (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  apply eventually_curry_iff.mpr
  filter_upwards with l
  apply eventually_curry_iff.mpr
  filter_upwards with r
  apply eventually_curry_iff.mpr
  filter_upwards with k
  apply eventually_curry_iff.mpr
  filter_upwards with y
  let s := levels r k y
  let g := fun z : Angle l × s.Draw => s.grid z.2 (offset l z.1) (l+1) (ordered l z.1)
  have hu (z) : ∀ᶠ N : ℕ in atTop,
      ‖cmean (fun x : Grid.Square N => test χ ψ ((g z).shape x))‖ ≤ ε/2 :=
    (hs.joint_aperiodic ha (g z)).norm.eventually
      (ge_mem_nhds (by rw [norm_zero]; positivity))
  filter_upwards [eventually_all.mpr hu] with N hn
  let i : Five := (l,r,k,y,N)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (conditional_nonneg _ _)]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply avg_le
  intro x
  rw [mean_prod]
  apply mean_bound
  intro w
  exact hn (x.1.1,fun p => if p.val ≤ s.R then x.1.2 p else w.2 p)

end Pythagorean.Joint

