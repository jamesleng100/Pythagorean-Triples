import Mathlib

/-!
# Rigidity of the identity M = K* M K = K M K*

The proof needs no spectral theorem. With P = K* K the error
‖M(x - P x)‖ is nondecreasing along the P-orbit of x. The sum
of its first n squared values never exceeds ‖x‖².
-/

noncomputable section

namespace Pythagorean.Cross

open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


structure Conserves (M K : H →L[ℂ] H) : Prop where
  bounded : ∀ x, ‖M x‖ ≤ ‖x‖
  forward : ∀ x, ‖K x‖ ≤ ‖x‖
  backward : ∀ x, ‖(K†) x‖ ≤ ‖x‖
  same : ∀ x, M x = (K†) (M (K x))
  reverse : ∀ x, M x = K (M ((K†) x))

namespace Conserves

variable {M K : H →L[ℂ] H} (h : Conserves M K)

include h

theorem flip : Conserves M (K†) := by
  constructor
  · exact h.bounded
  · exact h.backward
  · rw [adjoint_adjoint]; exact h.forward
  · rw [adjoint_adjoint]; exact h.reverse
  · rw [adjoint_adjoint]; exact h.same

theorem gram (x : H) : M x = (K†) (K (M ((K†) (K x)))) :=
  (h.same x).trans (congrArg (K†) (h.reverse (K x)))

theorem monotone_norm (x : H) : ‖M x‖ ≤ ‖M ((K†) (K x))‖ := by
  rw [h.gram x]
  exact (h.backward _).trans (h.forward _)

theorem dissipation (x : H) :
    ‖M (x - (K†) (K x))‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖(K†) (K x)‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (h.bounded _) 2).trans ?_
  rw [norm_sub_sq (𝕜 := ℂ),adjoint_inner_right,inner_self_eq_norm_sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (h.backward (K x)) 2]

theorem repeat_bound (n : ℕ) (x : H) :
    (n:ℝ) * ‖M (x - (K†) (K x))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction n generalizing x with
  | zero => simp [sq_nonneg]
  | succ n ih =>
    have ht := h.monotone_norm (x - (K†) (K x))
    have hs : (K†) (K (x - (K†) (K x))) = (K†) (K x) - (K†) (K ((K†) (K x))) := by
      rw [map_sub,map_sub]
    rw [hs] at ht
    have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add (hv.trans (ih _)) (h.dissipation x)).trans (by linarith)

theorem right_fixed (x : H) : M ((K†) (K x)) = M x := by
  have hz : ‖M (x - (K†) (K x))‖ ^ 2 = 0 := by
    by_contra hn
    obtain ⟨n,hn'⟩ := exists_nat_gt (‖x‖ ^ 2 / ‖M (x - (K†) (K x))‖ ^ 2)
    exact (not_lt_of_ge (h.repeat_bound n x)) ((div_lt_iff₀
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))).mp hn')
  rw [sq_eq_zero_iff,norm_eq_zero,map_sub,sub_eq_zero] at hz
  exact hz.symm

theorem fixed (x : H) : (K†) (K (M x)) = M x := by
  have ht := h.gram x
  rw [h.right_fixed x] at ht
  exact ht.symm

theorem commutes (x : H) : K (M x) = M (K x) := by
  have he := h.reverse (K x)
  rw [h.right_fixed x] at he
  exact he.symm

theorem isometric (x : H) : ‖K (M x)‖ = ‖M x‖ := by
  apply le_antisymm (h.forward _)
  exact (congrArg norm (h.fixed x).symm).trans_le (h.backward _)

end Conserves
end Pythagorean.Cross

