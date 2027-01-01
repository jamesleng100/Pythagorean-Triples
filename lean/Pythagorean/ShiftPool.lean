import Pythagorean.ShiftTest

/-!
# Simultaneous approximate dilation invariance by finite geometric averages
-/

noncomputable section

namespace Pythagorean.Cube

open Sieve Concentration Finset Filter
open scoped Topology ComplexConjugate

namespace Shift

theorem telescoping {K : ℕ} (hK : 0 < K) {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖cmean (fun i : Fin K => f (i.val+1)) - cmean (fun i : Fin K => f i.val)‖ ≤ 2 / K := by
  rw [← Sieve.mean_sub,cmean,Fintype.card_fin,Fin.sum_univ_eq_sum_range
    (fun i => f (i+1)-f i),sum_range_sub,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    ((add_le_add (hf K) (hf 0)).trans_eq (by norm_num))) (Nat.cast_nonneg _)

structure Pool where
  I : Type
  [finite : Fintype I]
  [inh : Nonempty I]
  v : I → ℕ
  pos : ∀ i, 0 < v i

attribute [instance] Pool.finite Pool.inh

def Pool.good (P : Pool) (s : Finset ℕ) (δ : ℝ) :=
  ∀ a ∈ s, ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    ‖cmean (fun i => f (a * P.v i)) - cmean (fun i => f (P.v i))‖ ≤ δ

theorem pool_exists {δ : ℝ} (hδ : 0 < δ) (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    ∃ P : Pool, P.good s δ := by
  obtain ⟨K,hK⟩ := exists_nat_gt (2/δ)
  have hr : (0:ℝ) < K := lt_trans (by positivity) hK
  have hp : 0 < K := by exact_mod_cast hr
  letI : NeZero K := ⟨hp.ne'⟩
  have he : 2 / (K:ℝ) ≤ δ := by
    rw [div_le_iff₀ hr,mul_comm]
    exact ((div_lt_iff₀ hδ).mp hK).le
  induction s using Finset.induction_on with
  | empty =>
    let P : Pool := { I := Unit, v := fun _ => 1, pos := fun _ => one_pos }
    exact ⟨P,fun _ hx => (notMem_empty _ hx).elim⟩
  | @insert a s ha ih =>
    obtain ⟨P,hP⟩ := ih (fun p h => hs p (mem_insert_of_mem h))
    have h₀ := hs a (mem_insert_self _ _)
    let R : Pool := {
      I := P.I × Fin K
      v := fun i => a ^ i.2.val * P.v i.1
      pos := fun i => mul_pos (pow_pos h₀ _) (P.pos _) }
    refine ⟨R,fun p h f hf => ?_⟩
    change ‖cmean (fun i : P.I × Fin K => f (p * (a ^ i.2.val * P.v i.1))) -
      cmean (fun i : P.I × Fin K => f (a ^ i.2.val * P.v i.1))‖ ≤ δ
    rw [Sieve.mean_prod,Sieve.mean_prod (I := P.I) (J := Fin K)
      (fun i => f (a ^ i.2.val * P.v i.1))]
    rcases mem_insert.mp h with heq|ht
    · subst p
      rw [← Sieve.mean_sub]
      apply mean_bound
      intro i
      simpa only [pow_succ',mul_assoc] using (telescoping hp
        (f := fun n => f (a ^ n * P.v i)) (fun _ => hf _)).trans he
    rw [exchange (fun i j => f (p * (a ^ j.val * P.v i)) : P.I → Fin K → ℂ),
      exchange (fun i j => f (a ^ j.val * P.v i) : P.I → Fin K → ℂ),← Sieve.mean_sub]
    refine mean_bound fun j => ?_
    simpa only [mul_left_comm (a ^ j.val) p] using
      hP p ht (fun n => f (a ^ j.val * n)) (fun _ => hf _)

theorem pool_bounded (P : Pool) : ∃ D : ℕ, 0 < D ∧ ∀ i, P.v i ≤ D := by
  obtain ⟨i⟩ := P.inh
  exact ⟨univ.sup P.v, (P.pos i).trans_le (le_sup (f := P.v) (mem_univ i)),
    fun j => le_sup (f := P.v) (mem_univ j)⟩

end Shift
end Pythagorean.Cube

