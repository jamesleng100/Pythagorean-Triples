import Pythagorean.Matching

/-!
# A small sample meeting the recovery requirement at every index
-/

noncomputable section

namespace Pythagorean.Recovery

open Finset

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {a b : I → J → I} {t : ℝ}

theorem sample_bound (h : ∀ i, Matching (a i) (b i)) (ht : 0 < t) (ht' : t < 1) :
    ∃ ω : Sample I, (∑ i, (bit ω i + missed (a i) (b i) univ ω)) ≤
      (Fintype.card I : ℝ) * (t + (1-t^2)^(Fintype.card J)) := by
  let f := fun i ω => bit ω i + missed (a i) (b i) univ ω
  let c := t + (1-t^2)^(Fintype.card J)
  let M := mean t (fun _ : Sample I => 1)
  have hmean (i) : mean t (f i) = c * M := by
    have he : mean t (f i) = mean t (fun ω => bit ω i) + mean t (missed (a i) (b i) univ) := by
      simp only [mean,f,mul_add,sum_add_distrib]
    rw [he,mean_bit_alone,mean_missed (h i),card_univ]
    exact (add_mul _ _ M).symm
  have he : mean t (fun ω => ∑ i, f i ω) = mean t (fun _ : Sample I => (Fintype.card I : ℝ) * c) := by
    rw [mean_sum univ t f]
    simp only [hmean,sum_const,card_univ,nsmul_eq_mul]
    simp only [M,mean,mul_one]
    rw [← sum_mul]
    ring
  by_contra! hn
  apply (lt_irrefl (mean t (fun ω => ∑ i, f i ω)))
  conv_lhs => rw [he]
  exact sum_lt_sum_of_nonempty univ_nonempty fun ω _ =>
    mul_lt_mul_of_pos_left (hn ω) (mass_pos ht ht' ω)

theorem small_set (h : ∀ i, Matching (a i) (b i)) (ht : 0 < t) (ht' : t < 1) :
    ∃ S : Finset I, (S.card : ℝ) ≤
      (Fintype.card I : ℝ) * (t + (1-t^2)^(Fintype.card J)) ∧
      ∀ i, i ∈ S ∨ ∃ j, a i j ∈ S ∧ b i j ∈ S := by
  classical
  obtain ⟨ω,hω⟩ := sample_bound h ht ht'
  let good := fun i => ω i = true ∨ ¬ ∃ j, ω (a i j) = true ∧ ω (b i j) = true
  let S := univ.filter good
  have mem (i) : i ∈ S ↔ good i := by simp [S]
  refine ⟨S,?_,?_⟩
  · apply le_trans _ hω
    have hs : (S.card : ℝ) = ∑ i ∈ S, (1:ℝ) := by simp
    rw [hs]
    have hn (i) : 0 ≤ bit ω i + missed (a i) (b i) univ ω :=
      add_nonneg (by unfold bit; split <;> norm_num) (missed_nonneg _ _)
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn i))
    intro i hi
    rcases (mem i).mp hi with hi | hi
    · rw [bit,if_pos hi]
      exact le_add_of_nonneg_right (missed_nonneg _ _)
    · rw [missed_all _ _ (fun j _ hj => hi ⟨j,hj⟩)]
      exact le_add_of_nonneg_left (by unfold bit; split <;> norm_num)
  · intro i
    by_cases hi : i ∈ S
    · exact Or.inl hi
    have he : ∃ j, ω (a i j) = true ∧ ω (b i j) = true := by
      by_contra hn
      exact hi ((mem i).mpr (Or.inr hn))
    obtain ⟨j,ha,hb⟩ := he
    exact Or.inr ⟨j,(mem _).mpr (Or.inl ha),(mem _).mpr (Or.inl hb)⟩

end Pythagorean.Recovery
