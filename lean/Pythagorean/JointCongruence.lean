import Pythagorean.LocalCells
import Pythagorean.LowBlock
import Pythagorean.PrimeUnits

/-!
# Removing a common nonunit factor before testing a local character

The depth of the outer residue ring can be taken arbitrarily large
after the low prime block has been fixed.
-/

noncomputable section

namespace Pythagorean

theorem Local.denominator_modulus {a b d k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ≡ b [MOD d^(k+1)]) (hv : ∀ p : ℕ, p.Prime → p ∣ d → b.factorization p ≤ k) :
    posNat a / posNat b ∈ Local.modulus d := by
  let c := Nat.gcd b (d^k)
  have hc : c ∣ b := Nat.gcd_dvd_left _ _
  have hd : c ∣ d^k := Nat.gcd_dvd_right _ _
  have h₀ := Nat.pos_of_dvd_of_pos hc hb
  have ht : a ≡ b [MOD c*d] := h.of_dvd (by rw [pow_succ]; exact Nat.mul_dvd_mul_right _ hd)
  have he : c ∣ a := (ht.dvd_iff (dvd_mul_right _ _)).mpr hc
  have hy := Nat.mul_div_cancel' hc
  have hx := Nat.mul_div_cancel' he
  have ha' : 0 < a/c := Nat.div_pos (Nat.le_of_dvd ha he) h₀
  have hb' : 0 < b/c := Nat.div_pos (Nat.le_of_dvd hb hc) h₀
  refine ⟨a/c,b/c,ha',hb',?_,Nat.ModEq.mul_left_cancel' h₀.ne' ?_,?_⟩
  · by_contra hn
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hl : p ^ b.factorization p ∣ c := Nat.dvd_gcd
      ((hp.pow_dvd_iff_le_factorization hb.ne').mpr le_rfl)
      (dvd_trans (pow_dvd_pow _ (hv p hp h₂)) (pow_dvd_pow_of_dvd h₂ _))
    have hh : p ^ (b.factorization p+1) ∣ b := by
      rw [pow_succ]
      exact (Nat.mul_dvd_mul hl h₁).trans (dvd_of_eq hy)
    exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hb.ne').mp hh)
  · rwa [hx,hy]
  · have hh := congrArg (fun n => posNat n) hx
    have hh' := congrArg (fun n => posNat n) hy
    dsimp only at hh hh'
    rw [posNat_mul h₀ ha'] at hh
    rw [posNat_mul h₀ hb'] at hh'
    rw [← hh,← hh',mul_div_mul_left_eq_div]

namespace Sieve.Scales

variable (s : Scales) {d a b : ℕ}

theorem deep_congr (hd : 0 < d) (hr : d ≤ s.R) (hy : d^(2*s.R+1) ≤ s.Y)
    (h : ∀ p : AtPrime s.Y, p.val ≤ s.R → a ≡ b [MOD power p]) :
    a ≡ b [MOD d^(2*s.R+1)] := by
  have ht (m : ℕ) (hm : ∀ p : AtPrime s.Y, p.val ≤ s.R → power p ∣ m) :
      d^(2*s.R+1) ∣ m := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hk
    by_cases h₀ : k = 0
    · simp [h₀]
    have hl := Nat.le_of_dvd hd (hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p h₀) hk))
    have hu := hl.trans hr
    have hk' := (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hd.ne')).mp hk
    have hq := Nat.factorization_lt p (pow_ne_zero (2*s.R+1) hd.ne')
    exact dvd_trans (pow_dvd_pow _ (show k ≤ 4*s.Y by omega))
      (hm (place hp (hu.trans (s.mid.trans s.high).le)) hu)
  rcases le_total a b with he|he
  · exact (Nat.modEq_iff_dvd' he).mpr (ht _ fun p hp =>
      (Nat.modEq_iff_dvd' he).mp (h p hp))
  · exact ((Nat.modEq_iff_dvd' he).mpr (ht _ fun p hp =>
      (Nat.modEq_iff_dvd' he).mp (h p hp).symm)).symm

theorem n_modulus (hd : 0 < d) (hr : d ≤ s.R) (hy : d^(2*s.R+1) ≤ s.Y)
    (z : s.Draw) {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N) (ha : 0 < a)
    (h : ∀ p : AtPrime s.Y, p.val ≤ s.R → a ≡ s.residue z p [MOD power p]) :
    posNat a / posNat ((s.grid z A B ho).shape x).n ∈ Local.modulus d := by
  let t := (s.grid z A B ho).shape x
  refine Local.denominator_modulus ha t.hn (s.deep_congr hd hr hy
    fun p hp => (h p hp).trans (s.realized_n z ho x p).symm) ?_
  intro p hp hpd
  have hl := (Nat.le_of_dvd hd hpd).trans hr
  let q := place hp (hl.trans (s.mid.trans s.high).le)
  have hn := s.realized_n z ho x q
  rw [residue,if_pos (show q.val ≤ s.R from hl)] at hn
  rw [ord_unit hp t.hn (s.exp_lt z q) (s.unit_prime z q) hn]
  simpa only [width,if_pos (show q.val ≤ s.R from hl)] using (s.exponent_bounds z q).2

end Sieve.Scales

end Pythagorean

