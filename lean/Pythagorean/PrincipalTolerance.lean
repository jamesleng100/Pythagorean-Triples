import Pythagorean.PrincipalAggregate

/-!
# The light-label bound is uniform in the height and the ambient group
-/

noncomputable section

namespace Pythagorean.Principal.Tree

variable {η τ : ℝ}

theorem mesh (d : ℝ) (hd : 0 ≤ d) (ht : 0 < τ) :
    ∃ m : ℕ, 0 < m ∧ (d*m+1)*d^2*(1/(m:ℝ))^2 ≤ τ := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((d+1)*d^2/τ)
  have hp : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hm' : 0 < m := by exact_mod_cast hp
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm'
  refine ⟨m,hm',?_⟩
  calc
    _ ≤ ((d+1)*m)*d^2*(1/(m:ℝ))^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (sq_nonneg _)
    _ = (d+1)*d^2/m := by field_simp
    _ ≤ τ := (div_le_iff₀ hp).mpr (by linarith only [(div_lt_iff₀ ht).mp hm])

theorem light_comparison (I : Type) [Fintype I] (he : 0 < η) (hu : η ≤ 1)
    (ht : 0 < τ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {G : Type} [CommGroup G] (T : Tree I G)
      (μ ν : Mass (I → G)), Independent ν → Near μ ν κ → ∀ l : ℕ,
        μ (T.lightSuccess ν η l) ≤ Fintype.card I * η + τ := by
  obtain ⟨m,hm,hm'⟩ := mesh (Fintype.card I) (by positivity) (half_pos ht)
  let A := errorFactor I m η
  have ha : 0 ≤ A := error_nonneg I m η
  let κ := τ / 2 / (A+1)
  have hp : 0 < κ := by unfold κ; positivity
  have hk : A*κ ≤ τ/2 := by
    have hh : κ*(A+1) = τ/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hp,hh]
  refine ⟨κ,hp,?_⟩
  intro G _ T μ ν hn h l
  have h' := T.aggregate hn he hu hp.le h hm l
  change errorFactor I m η * κ ≤ τ/2 at hk
  dsimp only at h'
  linarith only [h',hm',hk]

end Pythagorean.Principal.Tree

