import Pythagorean.Gram

/-!
# A closed subspace test for weak cancellation

Suppose every vector perpendicular to the tests is perpendicular to
every term of the sequence. Weak cancellation on the tests then gives
weak cancellation everywhere. The tests need not be a countable set.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter
open scoped Topology InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : Param → V) (u : ι → Weights) (P : Filter ι)

def weakNull : Submodule ℝ V where
  carrier := {v | Tendsto (fun k => (u k).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0)}
  zero_mem' := by simp only [Set.mem_setOf_eq,inner_zero_left,Weights.mean_const]; exact tendsto_const_nhds
  add_mem' := by
    intro v w hv hw
    change Tendsto (fun k => (u k).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0) at hv
    change Tendsto (fun k => (u k).mean fun p => ⟪w,b p⟫_ℝ) P (𝓝 0) at hw
    simp only [Set.mem_setOf_eq,inner_add_left,Weights.mean_add]
    simpa only [zero_add] using hv.add hw
  smul_mem' := by
    intro r v hv
    change Tendsto (fun k => (u k).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0) at hv
    simp only [Set.mem_setOf_eq,real_inner_smul_left,Weights.mean_mul]
    simpa only [mul_zero] using hv.const_mul r

theorem weakNull_closed (hb : ∀ p, ‖b p‖ ≤ 1) : IsClosed (weakNull b u P : Set V) := by
  apply isClosed_of_closure_subset
  intro v hv
  change Tendsto (fun k => (u k).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hv (ε/2) (by positivity)
  change Tendsto (fun k => (u k).mean fun p => ⟪w,b p⟫_ℝ) P (𝓝 0) at hw
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/2) (by positivity)] with k hk
  refine lt_of_le_of_lt (dist_triangle _ ((u k).mean fun p => ⟪w,b p⟫_ℝ) _) ?_
  have hi : dist ((u k).mean fun p => ⟪v,b p⟫_ℝ) ((u k).mean fun p => ⟪w,b p⟫_ℝ)
      ≤ dist v w := by
    rw [Real.dist_eq, ← Weights.mean_sub,dist_eq_norm]
    refine ((u k).abs_mean _).trans (((u k).mean_mono (g := fun _ => ‖v-w‖) ?_).trans_eq
      ((u k).mean_const _))
    intro p
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)).trans_eq (mul_one _))
  exact lt_of_lt_of_eq (add_lt_add (hi.trans_lt hd) hk) (add_halves _)

theorem weak_testing [CompleteSpace V] (hb : ∀ p, ‖b p‖ ≤ 1) (L : Set V)
    (ht : ∀ v ∈ L, Tendsto (fun k => (u k).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0))
    (hd : ∀ w : V, (∀ v ∈ L, ⟪v,w⟫_ℝ = 0) → ∀ p, ⟪b p,w⟫_ℝ = 0) (v : V) :
    Tendsto (fun k => (u k).mean fun p => ⟪v,b p⟫_ℝ) P (𝓝 0) := by
  let W := weakNull b u P
  letI : CompleteSpace W := (weakNull_closed b u P hb).completeSpace_coe
  obtain ⟨v₁,h₁,v₂,h₂,rfl⟩ := W.exists_add_mem_mem_orthogonal v
  have hz := hd v₂ (fun a ha => (W.mem_orthogonal _).mp h₂ _ (ht a ha))
  have hv : v₂ ∈ W := by
    change Tendsto (fun k => (u k).mean fun p => ⟪v₂,b p⟫_ℝ) P (𝓝 0)
    have hh (p) : ⟪v₂,b p⟫_ℝ = 0 := by rw [real_inner_comm,hz]
    simp only [hh,Weights.mean_const]
    exact tendsto_const_nhds
  exact W.add_mem h₁ hv

end Pythagorean.Lines

