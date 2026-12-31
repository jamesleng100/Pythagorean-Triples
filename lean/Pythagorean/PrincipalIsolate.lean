import Pythagorean.PrincipalAvoid
import Pythagorean.PrincipalAdjugate

/-!
# A cyclic variation can give positive mass only when its order is bounded
-/

noncomputable section

namespace Pythagorean.Principal

open Finset Equiv
open scoped Classical

variable {I X : Type} [Fintype I] {μ : Mass X} {A : Set X} {ε : ℝ}

def indexed (t : X → I → ℕ) (u : I → X) (i j : I) := t (u j) i

theorem isolate_score (q : ℕ) (he : 0 ≤ ε) {t : X → I → ℕ}
    (hd : Dispersed μ A (fun x i => (t x i : ZMod q)) ε)
    (ha : Fintype.card (Perm I) * ε < μ A) :
    ∃ u : I → X, (∀ j, u j ∈ A) ∧ ∀ σ : Perm I,
      score (indexed t u) 1 % q = score (indexed t u) σ % q → 1 = σ := by
  obtain ⟨u,hu,h⟩ := isolate_zero he hd ha univ
  refine ⟨u,hu,fun σ hσ => h σ (by simp) ?_⟩
  have hh : (score (indexed t u) 1 : ZMod q) = (score (indexed t u) σ : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hσ
  simp only [score,indexed,Perm.one_apply,Nat.cast_sum] at hh
  rw [discrepancy,sum_sub_distrib,sub_eq_zero]
  exact hh.symm

theorem local_annihilator {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R] [CharP R p]
    {v : I → M} {W : Submodule R M}
    {g : R} (hg : IsNilpotent (g-1)) (b : ℕ)
    (he : 0 ≤ ε) {t : X → I → ℕ}
    (hd : Dispersed μ A (fun x i => (t x i : ZMod (p^b))) ε)
    (ha : Fintype.card (Perm I) * ε < μ A)
    (h : ∀ x ∈ A, (∑ i, g^(t x i) • v i) ∈ W) (j : I) :
    (g^(p^b)-1) • v j ∈ W := by
  obtain ⟨u,hu,hσ⟩ := isolate_score _ he hd ha
  exact cyclic_annihilator hg b (indexed t u) hσ (fun i => h _ (hu i)) j

end Pythagorean.Principal

