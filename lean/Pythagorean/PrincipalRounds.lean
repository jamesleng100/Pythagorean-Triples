import Pythagorean.PrincipalCrossings
import Pythagorean.PrincipalBins

/-!
# A bounded list of level intervals with small crossing probability
-/

noncomputable section

namespace Pythagorean.Principal

open Set

variable {I G X : Type}

theorem Mass.finite_bound [Fintype I] (μ : Mass X) {P : I → X → Prop} {b : ℝ}
    (h : ∀ i, μ {x | P i x} ≤ b) :
    μ {x | ∃ i, P i x} ≤ Fintype.card I * b := by
  have he : {x | ∃ i, P i x} = ⋃ i ∈ Finset.univ, {x | P i x} := by
    ext x
    simp
  rw [he]
  exact (μ.cover Finset.univ (fun i => {x | P i x})).trans
    ((Finset.sum_le_sum (fun i _ => h i)).trans_eq
      (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]))

namespace Tree

variable [Fintype I] [CommGroup G] (T : Tree I G) {μ : Mass (I → G)} {m : ℕ}

theorem rounds (hu : μ univ = 1) (η : ℝ) (hm : 0 < m) (h : ℕ) :
    ∃ a b : Fin (Fintype.card I*m+1) → ℕ,
      (∀ r, a r ≤ b r ∧ b r ≤ h ∧ ∀ i,
        μ (T.crossing μ η i (a r) (b r)) ≤ 1/(m:ℝ)) ∧
      ∀ k ≤ h, ∃ r, a r ≤ k ∧ k ≤ b r := by
  let w := fun k => ∑ i, μ (T.rare μ η i k)
  have hw (k) : 0 ≤ w k := Finset.sum_nonneg fun _ _ => μ.nonneg _
  have hd (k) : w k ≤ Fintype.card I := by
    refine (Finset.sum_le_sum (fun i _ =>
      (μ.mono (subset_univ (T.rare μ η i k))).trans_eq hu)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  obtain ⟨a,b,ha,hb⟩ := buckets hm h w hw hd
  refine ⟨a,b,fun r => ⟨(ha r).1,(ha r).2.1,fun i => ?_⟩,hb⟩
  have he (j : I) := T.crossing_mass μ η j (ha r).1
  have hh : ∑ j, μ (T.crossing μ η j (a r) (b r)) = w (b r) - w (a r) := by
    simp only [he,Finset.sum_sub_distrib,w]
  refine (Finset.single_le_sum (f := fun j => μ (T.crossing μ η j (a r) (b r)))
    (fun _ _ => μ.nonneg _) (Finset.mem_univ i)).trans ?_
  rw [hh]
  exact (ha r).2.2

end Tree

end Pythagorean.Principal

