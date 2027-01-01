import Pythagorean.ProfileStrip

/-!
# Reading unit parts to a prescribed precision from a single congruence
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset Residues
open scoped Classical

variable {p H J m n Q : ℕ}

theorem shallow (hp : p.Prime) (hn : 0 < n) (h : ¬p^J ∣ n) : n.factorization p < J :=
  lt_of_not_ge fun hle => h ((hp.pow_dvd_iff_le_factorization hn.ne').mpr hle)

theorem val_agrees (hp : p.Prime) (hn : 0 < n) (h : ¬p^J ∣ n)
    (he : m ≡ n [MOD p^J]) :
    0 < m ∧ m.factorization p = n.factorization p := by
  have hm : 0 < m :=
    Nat.pos_of_ne_zero fun hz => h ((he.dvd_iff (dvd_refl _)).mp (hz ▸ dvd_zero _))
  refine ⟨hm,?_⟩
  have h' := mt (he.dvd_iff (dvd_refl _)).mp h
  rw [← valuation_mod hp hm h',← valuation_mod hp hn h,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr he]

theorem localUnit_agrees (hp : p.Prime) (hn : 0 < n) (h : ¬p^J ∣ n)
    (he : m ≡ n [MOD p^(J+H)]) : localUnit p H m = localUnit p H n := by
  obtain ⟨hm,hv⟩ := val_agrees hp hn h (he.of_dvd (pow_dvd_pow p (Nat.le_add_right J H)))
  apply Units.ext
  rw [localUnit_val hp hm,localUnit_val hp hn,ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left_cancel' (pow_pos hp.pos (n.factorization p)).ne'
  rw [← pow_add,strip_spec hp hn,← hv,strip_spec hp hm,hv]
  exact he.of_dvd (pow_dvd_pow p (Nat.add_le_add_right (shallow hp hn h).le H))

theorem sample_agrees [NeZero Q] (hd : p^H ∣ Q) (n : ℕ) :
    (n : ZMod Q).val ≡ n [MOD p^H] := by
  have he : (n : ZMod Q).val ≡ n [MOD Q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.natCast_zmod_val _)
  exact he.of_dvd hd

theorem localUnit_project (hp : p.Prime) (hn : 0 < n) :
    (p : ZMod (p^H)) ^ n.factorization p * (localUnit p H n : ZMod (p^H)) = n := by
  rw [localUnit_val hp hn,← Nat.cast_pow,← Nat.cast_mul,strip_spec hp hn]

end Pythagorean.Profiles

