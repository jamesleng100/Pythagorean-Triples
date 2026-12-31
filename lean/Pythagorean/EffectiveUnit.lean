import Pythagorean.MinimalSupport

/-!
# An element nonzero at every minimal prime with no maximal zero

The correct sufficient condition is nonvanishing at every prime
over the annihilator. For the minors below it follows from the
separation of the two slopes, also after further specialization.
-/

noncomputable section

namespace Pythagorean.Commuting

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R} {a r : R}

def RegularMod (I : Ideal R) (a : R) := ∀ J : Ideal R, J.IsPrime → I ≤ J → a ∉ J

theorem inverse_mod (ha : RegularMod I a) : ∃ b, b*a - 1 ∈ I := by
  have h : Ideal.span {a} ⊔ I = ⊤ := by
    by_contra hn
    obtain ⟨J,hJ,hle⟩ := Ideal.exists_le_maximal _ hn
    exact ha J hJ.isPrime (le_sup_right.trans hle)
      ((le_sup_left.trans hle) (Ideal.mem_span_singleton_self _))
  have he : 1 ∈ Ideal.span {a} ⊔ I := by rw [h]; trivial
  obtain ⟨b,c,hc,h'⟩ := Ideal.mem_span_singleton_sup.mp he
  exact ⟨b,by rw [← h',show b*a-(b*a+c) = -c by ring]; exact I.neg_mem hc⟩

theorem unit_mod (ha : RegularMod I a) : IsUnit (Ideal.Quotient.mk I a) := by
  obtain ⟨b,hb⟩ := inverse_mod ha
  have he : Ideal.Quotient.mk I (b*a) = 1 :=
    (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hb
  rw [map_mul,mul_comm] at he
  exact isUnit_of_dvd_one ⟨_,he.symm⟩

theorem unit_cancel_mem (ha : RegularMod I a) (h : a*r ∈ I) : r ∈ I := by
  obtain ⟨b,hb⟩ := inverse_mod ha
  have hh := I.sub_mem (I.mul_mem_left b h) (I.mul_mem_right r hb)
  rwa [sub_mul,one_mul,← mul_assoc,sub_sub_cancel] at hh

theorem unit_cancel_smul (ha : RegularMod I a) {v : M}
    (hv : ∀ c ∈ I, c • v = 0) (h : a • v = 0) : v = 0 := by
  obtain ⟨b,hb⟩ := inverse_mod ha
  have hh := hv _ hb
  rw [sub_smul,mul_smul,h,smul_zero,one_smul,zero_sub,neg_eq_zero] at hh
  exact hh

theorem jacobson_mod (h : ∀ J ∈ I.minimalPrimes, r ∈ J) :
    Ideal.Quotient.mk I r ∈ Ideal.jacobson (⊥ : Ideal (R ⧸ I)) := by
  obtain ⟨n,hn⟩ := vanish_power h
  apply Ideal.radical_le_jacobson
  apply Ideal.mem_radical_iff.mpr
  exact ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hn]; exact zero_mem _⟩

end Pythagorean.Commuting

