import Pythagorean.BlockValues

/-!
# The first and second prime products use disjoint inputs
-/

noncomputable section

namespace Pythagorean.Sieve.Scales

variable (s : Scales) (z : s.Draw) (p : AtPrime s.Y)
  {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N)

theorem first_order :
    ((s.grid z A B ho).shape x).first.factorization p.val =
      Nat.factorization 2 p.val + if p.val ≤ s.R then s.exponent z p else 0 := by
  let a := (s.grid z A B ho).shape x
  have ha : 0 < a.m := lt_trans a.hn a.hnm
  have hb : 0 < a.n := a.hn
  have hm : ¬ p.val ∣ a.m := avoid (s.block_residues z p ho x).1 Nat.zero_lt_one (prime p).one_lt
  change (2*a.m*a.n).factorization p.val = _
  rw [Nat.factorization_mul (by positivity) hb.ne',
    Nat.factorization_mul (by decide) ha.ne',Finsupp.add_apply,Finsupp.add_apply,ord_zero hm,
    add_zero]
  congr 1
  split
  next hl =>
    have hn := s.realized_n z ho x p
    rw [residue,if_pos hl] at hn
    exact ord_unit (prime p) hb (s.exp_lt z p) (s.unit_prime z p) hn
  next hl =>
    have hn := (s.block_residues z p ho x).2
    rw [if_neg hl] at hn
    have := s.low
    apply ord_zero
    exact avoid hn (by split <;> decide) (by split <;> omega)

variable {G : Type} [CommGroup G] (η : D →* G)

def lowProduct :=
  ∏ p : AtPrime s.Y, η (posNat p.val) ^
    (Nat.factorization 2 p.val + if p.val ≤ s.R then s.exponent z p else 0)

def highProduct :=
  ∏ p : AtPrime s.Y, η (posNat p.val) ^
    (if s.R < p.val ∧ p.val ≤ s.K then s.exponent z p else 0)

theorem low_equal (w : s.Draw) (h : ∀ p : AtPrime s.Y, p.val ≤ s.R → z p = w p) :
    s.lowProduct z η = s.lowProduct w η := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.val ≤ s.R
  · rw [exponent,exponent,h p hp]
  · rw [if_neg hp,if_neg hp]

theorem high_equal (w : s.Draw) (h : ∀ p : AtPrime s.Y, s.R < p.val → z p = w p) :
    s.highProduct z η = s.highProduct w η := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : s.R < p.val ∧ p.val ≤ s.K
  · rw [exponent,exponent,h p hp.1]
  · rw [if_neg hp,if_neg hp]

end Pythagorean.Sieve.Scales

