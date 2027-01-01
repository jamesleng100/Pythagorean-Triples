import Pythagorean.FHGram
import Pythagorean.HKChoose

/-!
# Off-diagonal cancellation along a scale
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Faces.SieveBox

variable {S : Scale} {N : ℕ → ℕ} {f g : ℕ → ℕ → ℂ}

def Separated (S : Scale) (N : ℕ → ℕ) (g : ℕ → ℕ → ℂ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    Tendsto (fun i => pair (S.M i) (N i) (g i) p q) S.U (𝓝 0)

theorem Separated.energy (h : Separated S N g) (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Bounded (f i)) (hg : ∀ i, Bounded (g i))
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ∀ᶠ i in S.U, ‖part (S.M i) (S.M i) (fun n => f i n *
      ∑ p ∈ s, term (N i) (f i) (g i) p n)‖^2 ≤ mass s + 1 := by
  let A (p q i : ℕ) := ‖gram (S.M i) (N i) (f i) (g i) p q‖
  have ha (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hl : p < q) :
      Tendsto (A p q) S.U (𝓝 0) :=
    squeeze_zero (fun i => norm_nonneg _) (fun i => gram_bound (hN i) hp.pos hl.le (hf i) _)
      (tendsto_zero_iff_norm_tendsto_zero.mp (h p q hp hq hl))
  let off (p q i : ℕ) := if p = q then 0 else A p q i
  have ho (p : ℕ) (hp : p ∈ s) (q : ℕ) (hq : q ∈ s) : Tendsto (off p q) S.U (𝓝 0) := by
    rcases lt_trichotomy p q with hl|rfl|hl
    · simp only [off,if_neg hl.ne]
      exact ha p q (hs _ hp) (hs _ hq) hl
    · simp only [off,if_true]
      exact tendsto_const_nhds
    refine (ha q p (hs _ hq) (hs _ hp) hl).congr' (Eventually.of_forall fun i => ?_)
    simp only [off,if_neg hl.ne',A]
    rw [gram_symm,RCLike.norm_conj]
  have ht := tendsto_finsetSum s (fun p hp => tendsto_finsetSum s (ho p hp))
  simp only [sum_const_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi
  apply (part_gram (S.prime i).pos (N i) (hf i) (g i) s).trans
  refine le_trans ?_ (add_le_add_right hi.le (mass s))
  rw [mass,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have he : 1/(p:ℝ) = ∑ q ∈ s, if p = q then 1/(p:ℝ) else 0 := by simp [hp]
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  by_cases heq : p = q
  · subst q
    simp only [off,if_true,add_zero]
    exact gram_diagonal (S.prime i).pos (hN i) (hs _ hp).pos (hf i) (hg i)
  simp only [off,if_neg heq,zero_add,A,le_refl]

end Pythagorean.Cube.FH
