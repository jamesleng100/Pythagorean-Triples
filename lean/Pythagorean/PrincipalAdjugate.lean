import Pythagorean.PrincipalDeterminant

/-!
# The adjugate argument modulo an arbitrary submodule
-/

noncomputable section

namespace Pythagorean.Principal

open Finset Equiv
open scoped Classical

variable {I R M : Type} [Fintype I] [CommRing R] [AddCommGroup M] [Module R M]
    {v : I → M} {W : Submodule R M}

theorem det_annihilates (A : Matrix I I R) (h : ∀ j, (∑ i, A i j • v i) ∈ W)
    (j : I) : A.det • v j ∈ W := by
  have hh : (∑ k, A.adjugate k j • (∑ i, A i k • v i)) ∈ W :=
    W.sum_mem fun k _ => W.smul_mem _ (h k)
  simp only [Finset.smul_sum,← mul_smul] at hh
  rw [sum_comm] at hh
  have he (i : I) : (∑ k, (A.adjugate k j * A i k) • v i) = (A*A.adjugate) i j • v i := by
    rw [← sum_smul,Matrix.mul_apply]
    congr 1
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [he,Matrix.mul_adjugate,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hh
  simpa using hh

theorem cyclic_annihilator {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R] [CharP R p]
    {g : R} (hg : IsNilpotent (g-1)) (b : ℕ) (a : I → I → ℕ)
    (hs : ∀ σ, score a 1 % (p^b) = score a σ % (p^b) → 1 = σ)
    (h : ∀ j, (∑ i, g^(a i j) • v i) ∈ W) (j : I) :
    (g^(p^b)-1) • v j ∈ W := by
  obtain ⟨z,hz⟩ := det_dvd hg b a hs
  rw [hz,mul_comm,mul_smul]
  exact W.smul_mem _ (det_annihilates (powerMatrix g a) h j)

end Pythagorean.Principal

