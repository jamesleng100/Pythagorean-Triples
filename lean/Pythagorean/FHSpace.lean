import Pythagorean.FHLaw

/-!
# Coordinate topology, compactness and Mathlib's arithmetic functions
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

theorem of_arithmetic {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) : Multiplicative (fun n => f n) :=
  ⟨fun n _ => hb n,fun _ _ _ _ hc => hf.2 hc⟩

def arithmeticPoint (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hb : ∀ n, ‖f n‖ ≤ 1) : functions :=
  ⟨fun n => f n,of_arithmetic hf hb,ArithmeticFunction.map_zero⟩

theorem full_bound {f : ℕ → ℂ} (hf : f ∈ functions) (n : ℕ) : ‖f n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,hf.2,norm_zero]
    exact zero_le_one
  exact hf.1.disk n h

theorem closed_functions : IsClosed functions := by
  let A (n : ℕ) := {f : ℕ → ℂ | ‖f n‖ ≤ 1}
  let B (m n : ℕ) := {f : ℕ → ℂ | f (m*n) = f m * f n}
  have he : functions = (⋂ n, A n) ∩
      (⋂ m : ℕ, ⋂ n : ℕ, ⋂ _ : 0 < m, ⋂ _ : 0 < n, ⋂ _ : m.Coprime n, B m n) ∩
      {f : ℕ → ℂ | f 0 = 0} := by
    ext f
    simp only [Set.mem_inter_iff,Set.mem_iInter,A,B,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨full_bound h,h.1.mul⟩,h.2⟩,
      fun h => ⟨⟨fun n _ => h.1.1 n,h.1.2⟩,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter (isClosed_iInter fun n => ?_)
    (isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)) ?_
  · exact isClosed_le (continuous_apply n).norm continuous_const
  · exact isClosed_eq (continuous_apply (m*n)) ((continuous_apply m).mul (continuous_apply n))
  exact isClosed_eq (continuous_apply 0) continuous_const

theorem compact_functions : IsCompact functions := by
  have hc : IsCompact {f : ℕ → ℂ | ∀ n, f n ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Metric.closedBall (0:ℂ) 1)
      (fun _ => isCompact_closedBall _ _)
  refine hc.of_isClosed_subset closed_functions (fun f hf n => ?_)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact full_bound hf n

instance : CompactSpace functions := isCompact_iff_compactSpace.mp compact_functions

/-- Continuity of each smoothed value in the topology of pointwise convergence. -/
theorem continuous_smooth {M : ℕ} (N : ℕ) (K : ZMod M → ℂ) (x : ZMod M) :
    Continuous (fun f : functions => smooth N K f.val x) := by
  unfold smooth
  exact (continuous_finsetSum _ fun n _ =>
    ((continuous_apply n).comp continuous_subtype_val).mul continuous_const).div_const _

end Pythagorean.Cube.FH
