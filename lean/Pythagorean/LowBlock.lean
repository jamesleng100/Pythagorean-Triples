import Pythagorean.PrimeBlocks

/-!
# Every fixed modulus eventually sees the pair of residues (1, 0)
-/

noncomputable section

namespace Pythagorean.Sieve.Scales

variable (s : Scales) {d : ℕ}

theorem low_dvd (hd : 0 < d) (h : d ≤ s.R) (m : ℕ)
    (hm : ∀ p : AtPrime s.Y, p.val ≤ s.R → p.val ^ s.R ∣ m) : d ∣ m := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h₀ : k = 0
  · simp [h₀]
  have hp' := Nat.le_of_dvd hd (dvd_trans (dvd_pow_self p h₀) hk)
  have hpR := hp'.trans h
  have hpY := hpR.trans (s.mid.trans s.high).le
  have hk' := (hp.pow_dvd_iff_le_factorization hd.ne').mp hk
  have hkR : k ≤ s.R := hk'.trans ((Nat.factorization_lt _ hd.ne').le.trans h)
  exact dvd_trans (pow_dvd_pow _ hkR) (hm (place hp hpY) hpR)

theorem first_power (p : AtPrime s.Y) : p.val ^ s.R ∣ power p := by
  have := s.mid
  have := s.high
  exact pow_dvd_pow _ (by omega)

theorem divides_modulus (hd : 0 < d) (h : d ≤ s.R) : d ∣ modulus s.Y :=
  s.low_dvd hd h _ fun p _ => dvd_trans (s.first_power p) (low_modulus p)

theorem divides_residue (hd : 0 < d) (h : d ≤ s.R) (z : s.Draw) :
    d ∣ combine (s.residue z) := by
  apply s.low_dvd hd h
  intro p hp
  have hh := (combine_at (s.residue z) p).of_dvd (s.first_power p)
  have he : s.R ≤ s.exponent z p := by
    simpa [width,hp] using (s.exponent_bounds z p).1
  rw [residue,if_pos hp] at hh
  exact Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow _ he) _)))

theorem fixed_residues (hd : 0 < d) (h : d ≤ s.R) (z : s.Draw)
    {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N) :
    ((s.grid z A B ho).shape x).m ≡ 1 [MOD d] ∧
    ((s.grid z A B ho).shape x).n ≡ 0 [MOD d] := by
  have hq := s.divides_modulus hd h
  exact ⟨((s.grid z A B ho).first_residue x).of_dvd hq,
    (((s.grid z A B ho).second_residue x).of_dvd hq).trans
      (Nat.modEq_zero_iff_dvd.mpr (s.divides_residue hd h z))⟩

end Pythagorean.Sieve.Scales
