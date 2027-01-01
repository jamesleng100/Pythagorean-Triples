import Pythagorean.LocalCombine
import Pythagorean.LocalPrime
import Pythagorean.LocalPeriod

/-!
# A product of valuation factors at sufficiently large primes
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Finset Filter
open scoped Classical Topology

variable {L : Eight → Lattice} {G : Type} [CommGroup G]
    {H p M : ℕ} {s : Finset ℕ}

theorem table_insert (U : D →* G) (hi : p ∉ s) (he : M = period (insert p s) H)
    (hc : (p^H).Coprime (period s H)) [NeZero M] :
    ∀ n : ℕ, tableAt U (insert p s) H M n =
      merge hc (entry U p H) (table U s H) n := by
  intro n
  subst M
  rw [show tableAt U (insert p s) H (period (insert p s) H) n =
        table U (insert p s) H n from rfl,
    table_nat,prod_insert hi,merge_cast,table_nat]

theorem table_independent (hL : Separate L) (U : D →* G) (hh : 0 < H)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ cap L < q) (M : ℕ) [NeZero M] (he : M = period s H) :
    Independent L (tableAt U s H M) (∑ p ∈ s, loss p) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    simp only [period,prod_empty] at he
    subst M
    simp only [tableAt,prod_empty,sum_empty]
    exact Independent.one L G
  | @insert p s hi ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht := fun q hq => hs q (mem_insert_of_mem hq)
    have hr := fun q hq => (ht q hq).1
    have hc := period_coprime hp.1 hr hi H H
    letI : NeZero (period s H) := ⟨(period_pos hr H).ne'⟩
    letI : NeZero (p^H) := ⟨(pow_pos hp.1.pos H).ne'⟩
    have h₁ : Independent L (entry U p H) (loss p) := by
      refine prime_discrepancy hL hp.1 hp.2 hh ?_
      intro a ha
      rw [entry,Nat.factorization_eq_zero_of_not_dvd ha,pow_zero]
    have h₂ := ih ht (period s H) rfl
    have he' : M = p^H * period s H := by simp only [he,period,prod_insert hi]
    rw [he'] at he
    subst M
    have hx : tableAt U (insert p s) H (p^H * period s H) =
        merge hc (entry U p H) (table U s H) := by
      funext x
      obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:ZMod (p^H * period s H)) = x :=
        ⟨_,ZMod.natCast_zmod_val _⟩
      exact table_insert U hi he hc n
    rw [hx,sum_insert hi]
    exact h₁.combine h₂ hc

theorem loss_tail {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, Y < p) → (∑ p ∈ s, loss p) < ε := by
  have hu : Summable loss := by
    have hh := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left (8:ℝ)
    change Summable (fun p : ℕ => (Fintype.card Eight:ℝ) * (Fintype.card Eight * (8 / (p:ℝ)^2)))
    simpa only [← mul_div_assoc,mul_one] using
      (hh.mul_left (Fintype.card Eight:ℝ)).mul_left (Fintype.card Eight:ℝ)
  obtain ⟨t,ht⟩ := summable_iff_vanishing.mp hu (Set.Iio ε) (gt_mem_nhds he)
  refine ⟨t.sup id,fun s hs => ht s (Finset.disjoint_left.mpr fun p hp hp' => ?_)⟩
  exact (hs p hp).not_ge (Finset.le_sup (f := id) hp')

end Pythagorean.Residues

