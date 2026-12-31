import Mathlib

/-!
# A finite polynomial witness of algebraicity over a subfield
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Finset

variable {K : Type} [Field K] {n : ℕ}

def witness (n : ℕ) (c : ℕ → K) := ∑ i ∈ range n, C (c i) * X^i

theorem witness_nonzero {c : ℕ → K} {i : ℕ} (hi : i < n) (hc : c i ≠ 0) :
    witness n c ≠ 0 := by
  have he : (witness n c).coeff i = c i := by
    unfold witness
    rw [finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    intro j _ hj
    simp [coeff_C_mul,coeff_X_pow,hj,hj.symm]
  exact fun h => hc (he.symm.trans (by simp [h]))

theorem witness_degree (n : ℕ) (c : ℕ → K) : (witness n c).natDegree ≤ n := by
  induction n with
  | zero => simp [witness]
  | succ n ih =>
    rw [witness,sum_range_succ]
    apply natDegree_add_le_of_degree_le
    · exact ih.trans (Nat.le_succ _)
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)

theorem eval_witness {L : Type} [Field L] (φ : K →+* L) (x : L) (c : ℕ → K) :
    (witness n c).eval₂ φ x = ∑ i ∈ range n, φ (c i) * x^i := by
  simp [witness,eval₂_finsetSum,eval₂_mul]

theorem algebraic_iff_witness (B : Subfield K) (y : K) :
    IsAlgebraic B y ↔ ∃ (n i : ℕ) (c : ℕ → K), i < n ∧ c i ≠ 0 ∧ (∀ j, c j ∈ B) ∧
      (∑ j ∈ range n, c j * y^j) = 0 := by
  constructor
  · rintro ⟨p,hp,he⟩
    refine ⟨p.natDegree+1,p.natDegree,fun i => (p.coeff i : K),Nat.lt_succ_self _,?_,
      fun j => (p.coeff j).property,?_⟩
    · exact fun h => leadingCoeff_ne_zero.mpr hp (Subtype.ext h)
    rw [aeval_def,eval₂_eq_sum_range] at he
    exact he
  rintro ⟨n,i,c,hi,hc,ht,he⟩
  let a := fun j => (⟨c j,ht j⟩ : B)
  have ha : a i ≠ 0 := fun h => hc (congrArg Subtype.val h)
  refine ⟨witness n a,witness_nonzero hi ha,?_⟩
  rw [aeval_def,eval_witness]
  exact he

end Pythagorean.Faces

