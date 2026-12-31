import Pythagorean.Chinese

/-!
# Reading exact valuations from residues of linear factors
-/

noncomputable section

namespace Pythagorean.Sieve

variable {p e y a u : ℕ}

theorem ord_zero (ha : ¬p ∣ a) : a.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd ha

theorem ord_of_dvd (hp : p.Prime) (ha : 0 < a) (hl : p^e ∣ a) (hu : ¬p^(e+1) ∣ a) :
    a.factorization p = e := by
  rw [hp.pow_dvd_iff_le_factorization ha.ne'] at hl hu
  omega

theorem not_next (hp : p.Prime) (hu : ¬p ∣ u) : ¬ p^(e+1) ∣ p^e*u := by
  rw [pow_succ]
  intro h
  exact hu (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h)

theorem ord_unit (hp : p.Prime) (ha : 0 < a) (hy : e < y) (hu : ¬p ∣ u)
    (he : a ≡ p^e*u [MOD p^y]) : a.factorization p = e := by
  apply ord_of_dvd hp ha
  · exact (he.dvd_iff (pow_dvd_pow _ hy.le)).mpr (dvd_mul_right _ _)
  · exact mt (he.dvd_iff (pow_dvd_pow _ hy)).mp (not_next hp hu)

theorem ord_neg_unit (hp : p.Prime) (ha : 0 < a) (hy : e < y) (hu : ¬p ∣ u)
    (he : a + p^e*u ≡ 0 [MOD p^y]) : a.factorization p = e := by
  have hh : p^(e+1) ∣ a + p^e*u := (pow_dvd_pow p hy).trans (Nat.modEq_zero_iff_dvd.mp he)
  apply ord_of_dvd hp ha
  · exact (Nat.dvd_add_iff_left (dvd_mul_right (p^e) u)).mpr ((pow_dvd_pow p (Nat.le_succ e)).trans hh)
  · intro h
    exact not_next hp hu ((Nat.dvd_add_iff_right h).mpr hh)

theorem second_split (z : Param) (p : ℕ) :
    z.second.factorization p = (z.m-z.n).factorization p + (z.m+z.n).factorization p := by
  have hl := Nat.sub_pos_of_lt z.hnm
  have hn := z.hn
  have he : z.second = (z.m-z.n)*(z.m+z.n) := by
    rw [Param.second,Nat.sq_sub_sq]
    apply mul_comm
  rw [he,Nat.factorization_mul hl.ne' (by positivity)]
  rfl

theorem difference_congr {z : Param} {q b : ℕ} (hm : z.m ≡ 1 [MOD q]) (hn : z.n ≡ 1+b [MOD q]) :
    z.m-z.n+b ≡ 0 [MOD q] := by
  have h : z.m-z.n+(1+b) ≡ 1 [MOD q] := by
    refine ((Nat.ModEq.refl _).add hn.symm).trans ?_
    rwa [Nat.sub_add_cancel z.hnm.le]
  rw [show z.m-z.n+(1+b) = 1+(z.m-z.n+b) by omega] at h
  exact Nat.ModEq.add_left_cancel' 1 (by simpa only [add_zero] using h)

end Pythagorean.Sieve
