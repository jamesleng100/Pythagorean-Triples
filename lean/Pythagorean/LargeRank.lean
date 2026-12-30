import Mathlib

/-!
# Lower rank bound from distinct characters

A common nonvanishing linear functional exists on any finite list
of nonzero vectors over an infinite field. Once the rows have been
divided by these values, character independence bounds their number
by twice the dimension of the span.
-/

noncomputable section

namespace Pythagorean.Recovery

open Module Set

variable {K V I L : Type} [Field K] [AddCommGroup V] [Module K V]

theorem simultaneous_dual [Infinite K] (s : Finset I) (u : I → V)
    (hu : ∀ i ∈ s, u i ≠ 0) : ∃ f : Dual K V, ∀ i ∈ s, f (u i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf⟩ := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one K (hu i (Finset.mem_insert_self _ _))
    let bad := fun j => -(f (u j)) / g (u j)
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ((insert i s).image bad)
    refine ⟨f + c • g,?_⟩
    intro j hj
    change f (u j) + c * g (u j) ≠ 0
    intro he
    by_cases hz : g (u j) = 0
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact one_ne_zero (hg.symm.trans hz)
      · exact hf j hj (by simpa [hz] using he)
    · apply hc
      apply Finset.mem_image.mpr
      exact ⟨j,hj,(div_eq_iff hz).mpr (eq_neg_of_add_eq_zero_right he).symm⟩

def rows (v w : L → V) (r s : L → K) : (Dual K V × Dual K V) →ₗ[K] (L → K) where
  toFun p x := p.1 (v x) * r x + p.2 (w x) * s x
  map_add' f g := by
    funext x
    change (f.1 (v x) + g.1 (v x)) * r x + (f.2 (w x) + g.2 (w x)) * s x =
      f.1 (v x) * r x + f.2 (w x) * s x + (g.1 (v x) * r x + g.2 (w x) * s x)
    ring
  map_smul' a f := by
    funext x
    change a * f.1 (v x) * r x + a * f.2 (w x) * s x =
      a * (f.1 (v x) * r x + f.2 (w x) * s x)
    ring

theorem large_rank [Fintype I] [MulOneClass L] [Module.Finite K V]
    (v w : L → V) (r s : L → K) (χ : I → L →* K) (hi : Function.Injective χ)
    (h : ∀ i, ∃ p : Dual K V × Dual K V, ∀ x, χ i x =
      p.1 (v x) * r x + p.2 (w x) * s x) :
    Fintype.card I ≤ 2 * finrank K V := by
  choose p hp using h
  have he : rows v w r s ∘ p = fun i x => χ i x := funext fun i => funext fun x => (hp i x).symm
  have hh : LinearIndependent K p := by
    apply LinearIndependent.of_comp (rows v w r s)
    rw [he]
    exact (linearIndependent_monoidHom L K).comp χ hi
  have hn := hh.fintype_card_le_finrank
  rw [Module.finrank_prod,Subspace.dual_finrank_eq,← two_mul] at hn
  exact hn

end Pythagorean.Recovery
