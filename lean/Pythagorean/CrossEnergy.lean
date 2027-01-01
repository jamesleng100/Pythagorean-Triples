import Pythagorean.CrossCompact

/-!
# Compactness from a square-integrable kernel

For a finite orthogonal family v, the tensors (T v) ⊗ conj v
are orthogonal. Subtract their sum from the kernel vector and
expand the squared norm. This gives a bound independent of the
number of vectors.
-/

noncomputable section

namespace Pythagorean.Cross

open ContinuousLinearMap
open scoped InnerProductSpace

variable {A B E : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem compact_of_kernel (T : B →L[ℂ] A) (R : A → B → E) (k : E)
    (hr : ∀ u v w z, ⟪R u v,R w z⟫_ℂ = ⟪u,w⟫_ℂ * ⟪z,v⟫_ℂ)
    (hk : ∀ u v, ⟪R u v,k⟫_ℂ = ⟪u,T v⟫_ℂ) : IsCompactOperator T := by
  classical
  apply compact_of_energy T (‖k‖^2)
  intro s hs
  let r (v : B) := R (T v) v
  let a := ∑ v ∈ s, r v
  have hA (x : A) : ⟪x,x⟫_ℂ = (↑‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x
  have hB (x : B) : ⟪x,x⟫_ℂ = (↑‖x‖:ℂ)^2 := inner_self_eq_norm_sq_to_K x
  have hp : Complex.re ⟪a,k⟫_ℂ = ∑ v ∈ s, ‖T v‖ ^ 2 := by
    simp only [a,r,sum_inner,Complex.re_sum,hk,hA,
      ← Complex.ofReal_pow,Complex.ofReal_re]
  have hq : ‖a‖^2 ≤ ∑ v ∈ s, ‖T v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change Complex.re ⟪a,a⟫_ℂ ≤ _
    unfold a
    rw [sum_inner,Complex.re_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [inner_sum,Finset.sum_eq_single_of_mem v hv]
    · have hv' : ‖v‖ ^ 2 ≤ 1 := by nlinarith [hs.1 v hv,norm_nonneg v]
      simp only [r,hr,hA,hB,← Complex.ofReal_pow,← Complex.ofReal_mul,
        Complex.ofReal_re]
      exact mul_le_of_le_one_right (sq_nonneg _) hv'
    intro w hw hne
    rw [show ⟪r v,r w⟫_ℂ = _ from hr (T v) v (T w) w,hs.2 w hw v hv hne,mul_zero]
  have hn := sq_nonneg ‖a-k‖
  rw [norm_sub_sq (𝕜 := ℂ)] at hn
  change 0 ≤ ‖a‖^2 - 2 * Complex.re ⟪a,k⟫_ℂ + ‖k‖^2 at hn
  linarith

end Pythagorean.Cross

