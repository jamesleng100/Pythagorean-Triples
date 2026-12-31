import Pythagorean.PrincipalRows
import Pythagorean.PrincipalIteration

/-!
# Applying a finite model to the sampled linear forms
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Commuting PrimeScale Concentration Finset

def models (K : Type) [Field K] : Set Scheme :=
  {T | ∃ (R M : Type) (_ : CommRing R) (_ : Algebra K R) (_ : AddCommGroup M) (_ : Module R M)
    (J : Ideal R) (_ : ∃ k : ℕ, J ^ k = ⊥) (f : D →* Rˣ) (h : ∀ q, (f q:R)-1 ∈ J)
    (c : Four → Rˣ) (v : Four → M), T = tree J f h c v}

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {η f : D →* Rˣ}
    {N k : ℕ} {L : Eight → Lattice} {c : Four → Rˣ} {v : Four → M} {J : Ideal R}

theorem models_cover (hj : J ^ k = ⊥) (h : ∀ q, (f q:R)-1 ∈ J)
    (hf : ∀ n ≤ 2*N, f (posNat n) = η (posNat n)) :
    (∑ z ∈ box N, flag (Inside L N z ∧ equation η L c v z)) / scale N ≤
      portion L N ((tree J f h c v).pass k) := by
  refine div_le_div_of_nonneg_right (sum_le_sum fun z _ => ?_) (scale_pos _).le
  by_cases ha : Inside L N z ∧ equation η L c v z
  · have he (j : Eight) : f (inputs L z j) = η (positive (dot (L j) z)) := by
      have ht := (ha.1 j).2
      exact hf _ (by omega)
    have hz : inputs L z ∈ (tree J f h c v).pass k := by
      rw [tree_end hj]
      have hh := ha.2
      simp only [equation,label,Units.val_mul,mul_smul] at hh
      simp only [row,term,orbit,pair,map_mul,he,Units.val_mul,mul_smul]
      exact hh
    rw [flag,if_pos ha,flag,if_pos ⟨ha.1,hz⟩]
  rw [flag,if_neg ha]
  exact (flag_bounds _).1

theorem models_atom (hj : J ^ k = ⊥) (h : ∀ q, (f q:R)-1 ∈ J)
    (hf : ∀ n ≤ 2*N, f (posNat n) = η (posNat n)) (hv : ∀ i, Faithful R (v i))
    {a : ℝ} (ha : atoms N (tree J f h c v) k a) (hn : 0 < N) :
    ∃ u, a ≤ mean (↑(2*N:ℕ)) (fun n => flag (η (posNat n) = u)) := by
  let j : Eight := ((false,false),false)
  obtain ⟨q,hq⟩ := ha j
  refine ⟨f q,hq.trans (mean_mono (by positivity) ?_)⟩
  intro n hn'
  have ht : n ≤ 2*N := by
    simpa only [Nat.floor_natCast] using (mem_Icc.mp hn').2
  rw [tree_final_prefix hj h hv,hf n ht]

end Pythagorean.Principal

