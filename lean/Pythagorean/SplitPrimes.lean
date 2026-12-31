import Pythagorean.SparsePrimes
import Pythagorean.BlockValues

/-!
# Divergence of the reciprocal sum over split primes

Every positive pair has a primitive part whose norm has a split
prime divisor. Apply this on a grid avoiding every small prime in
the norm. The exceptional-prime estimate rules out convergence.
-/

noncomputable section

namespace Pythagorean.Gaussian

open Sieve Concentration Finset Filter

def splitPrimes := {p : ℕ | 2 < p ∧ IsSquare (-1 : ZMod p)}

theorem primitive_prime (a : Param) :
    ∃ p : ℕ, p.Prime ∧ IsSquare (-1 : ZMod p) ∧ p ∣ a.third := by
  have hg : 0 < a.m.gcd a.n := Nat.pos_of_ne_zero fun h =>
    a.hn.ne' (Nat.gcd_eq_zero_iff.mp h).2
  obtain ⟨g,x,y,_,hc,hm,hn⟩ := Nat.exists_coprime' hg
  have hx : x ≠ 0 := by
    intro hh
    exact (a.hn.trans a.hnm).ne' (by rw [hm,hh]; simp)
  have hy : y ≠ 0 := by
    intro hh
    exact a.hn.ne' (by rw [hn,hh]; simp)
  have hl : x^2 + y^2 ≠ 1 := by
    have : 0 < x^2 := pow_pos (Nat.pos_of_ne_zero hx) _
    have : 0 < y^2 := pow_pos (Nat.pos_of_ne_zero hy) _
    omega
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hl
  exact ⟨p,hp,ZMod.isSquare_neg_one_of_dvd hd
    (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc),hd.trans
      ⟨g^2,by rw [Param.third,hm,hn]; ring⟩⟩

theorem forced (s : Scales) (z : s.Draw) {N : ℕ} (x : Grid.Square N) :
    exceptional splitPrimes s.Y ((s.grid z 0 0 le_rfl).shape x) := by
  let a := (s.grid z 0 0 le_rfl).shape x
  obtain ⟨p,hp,hs,hd⟩ := primitive_prime a
  have hy : s.Y < p := by
    by_contra! he
    have h₁ : 1 ≤ a.third.factorization p :=
      (hp.pow_dvd_iff_le_factorization a.third_pos.ne').mp (by rwa [pow_one])
    have h₂ : a.third.factorization p = 0 := s.third_order z (place hp he) le_rfl x
    omega
  have := s.low
  have := s.mid
  have := s.high
  exact ⟨p,hp,⟨by omega,hs⟩,hy,Or.inr (Or.inr hd)⟩

theorem not_sparse : ¬ Sparse splitPrimes := by
  intro hh
  obtain ⟨b,hb⟩ := sparse_grid hh (by norm_num : (0:ℝ) < 1/2)
  let s := levels 0 0 b
  let z : s.Draw := Classical.choice inferInstance
  have he : b ≤ s.Y := by simp [s,levels]
  obtain ⟨N,hN⟩ := (hb _ he (s.grid z 0 0 le_rfl) rfl).exists
  simp only [flag,if_pos (forced s z _),avg_const] at hN
  norm_num at hN

theorem large_family (M : ℝ) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∈ splitPrimes) ∧
      M < ∑ p ∈ s, 1/(p:ℝ) := by
  have h := not_sparse
  unfold Sparse at h
  push Not at h
  obtain ⟨δ,hd,h⟩ := h
  have aux (n : ℕ) : ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∈ splitPrimes) ∧
      (n:ℝ)*δ ≤ ∑ p ∈ s, 1/(p:ℝ) := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hh⟩ := ih
      obtain ⟨t,ht,h'⟩ := h (s.sup id)
      have hj : Disjoint s t := disjoint_left.mpr fun p hp hp' =>
        not_le.mpr (ht p hp').2.2 (le_sup (f := id) hp)
      refine ⟨s ∪ t,?_,?_⟩
      · intro p hp
        rcases mem_union.mp hp with h₁|h₂
        · exact hs p h₁
        exact ⟨(ht p h₂).1,(ht p h₂).2.1⟩
      · rw [sum_union hj,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add hh h'
  obtain ⟨n,hn⟩ := exists_nat_gt (M/δ)
  obtain ⟨s,hs,hh⟩ := aux n
  exact ⟨s,hs,((div_lt_iff₀ hd).mp hn).trans_le hh⟩

end Pythagorean.Gaussian

