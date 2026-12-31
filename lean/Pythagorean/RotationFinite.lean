import Pythagorean.Rotation
import Pythagorean.FibreSpread

/-!
# Conditional uniformity by averaging translations on a finite group
-/

noncomputable section

namespace Pythagorean

open Filter Recovery TopologicalSpace
open scoped Topology

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}

theorem RotationTest.finite (h : RotationTest u P) : UniformQuotients u P := by
  classical
  intro G _ _ η hη f
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let X := fun p => η (legOne p)
  let Y := fun p => η (legTwo p)
  let a := fun g p => f (X p) (Y p) - f (g*X p) (Y p)
  have ha (g : G) : Tendsto (fun i => (u i).mean (a g)) P (𝓝 0) := by
    obtain ⟨q,rfl⟩ := hη g
    exact h η (Function.uncurry f) (continuous_of_discreteTopology) q
  let n := (Fintype.card G : ℝ)
  have hn : n ≠ 0 := by unfold n; positivity
  have hh : Tendsto (fun i => n⁻¹ * ∑ g, (u i).mean (a g)) P (𝓝 0) := by
    have ht := (tendsto_finsetSum Finset.univ (fun g _ => ha g)).const_mul n⁻¹
    simpa using ht
  have hsum (p) : (∑ g, f (g*X p) (Y p)) = (∑ x, f x (Y p)) :=
    Equiv.sum_comp (Equiv.mulRight (X p)) (fun x => f x (Y p))
  apply hh.congr'
  filter_upwards with i
  rw [← Weights.mean_sum,← Weights.mean_mul]
  apply Weights.mean_congr
  intro p _
  change n⁻¹ * ∑ g, a g p = f (X p) (Y p) - (∑ x, f x (Y p)) / n
  unfold a
  rw [Finset.sum_sub_distrib,hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change n⁻¹ * (n * f (X p) (Y p) - _) = _
  rw [mul_sub,inv_mul_cancel_left₀ hn,div_eq_inv_mul]

end Pythagorean
