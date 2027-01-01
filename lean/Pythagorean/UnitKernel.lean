import Pythagorean.ProfilePredict

/-!
# The kernel of reduction between prime-power unit groups

Its order is a power of the residue characteristic. This removes all
higher unit levels away from the distinguished characteristic.
-/

noncomputable section

namespace Pythagorean.Profiles

open scoped Classical

theorem card_kernel {G H : Type} [CommGroup G] [CommGroup H] (f : G →* H)
    (hf : Function.Surjective f) :
    Nat.card G = Nat.card H * Nat.card f.ker := by
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,he]

variable {p ℓ K H : ℕ}

theorem units_kernel (hp : p.Prime) (hk : 0 < K) (hl : K ≤ H) :
    Nat.card (ZMod.unitsMap (pow_dvd_pow p hl)).ker = p^(H-K) := by
  letI : NeZero (p^H) := ⟨(pow_pos hp.pos _).ne'⟩
  letI : NeZero (p^K) := ⟨(pow_pos hp.pos _).ne'⟩
  have he := card_kernel _ (ZMod.unitsMap_surjective (pow_dvd_pow p hl))
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (ZMod (p^K))ˣ from Nat.card_pos)
  rw [← he]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (hk.trans_le hl),Nat.totient_prime_pow hp hk]
  rw [mul_right_comm,← pow_add,show K-1+(H-K) = H-1 by omega]

theorem units_trivial (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hh : 0 < H)
    (χ : (ZMod (p^H))ˣ →* Circle) (hχ : ∀ x, ∃ a : ℕ, χ x ^ (ℓ^a) = 1)
    {x : (ZMod (p^H))ˣ} (hx : ZMod.unitsMap (dvd_pow_self p hh.ne') x = 1) :
    χ x = 1 := by
  letI : NeZero (p^H) := ⟨(pow_pos hp.pos _).ne'⟩
  let f := ZMod.unitsMap (pow_dvd_pow p (show 1 ≤ H from hh))
  have hf : Nat.card f.ker = p^(H-1) := units_kernel hp one_pos hh
  have hx' : x ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    have hz (d : ℕ) (hd : d ∣ p^H) (he : d = p) : ZMod.unitsMap hd x = 1 := by
      subst d
      exact hx
    exact hz _ _ (pow_one _)
  have hu : x^(p^(H-1)) = 1 := by
    rw [← hf]
    exact orderOf_dvd_iff_pow_eq_one.mp (f.ker.orderOf_dvd_natCard hx')
  obtain ⟨a,ha⟩ := hχ x
  have hd : orderOf (χ x) ∣ p^(H-1) :=
    orderOf_dvd_iff_pow_eq_one.mpr (by rw [← map_pow,hu,map_one])
  have hd' := Nat.dvd_gcd hd (orderOf_dvd_iff_pow_eq_one.mpr ha)
  rw [(Nat.coprime_pow_primes _ _ hp hl hne).gcd_eq_one] at hd'
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd')

theorem unit_descends (hp : p.Prime) (hl : ℓ.Prime) (hne : p ≠ ℓ) (hh : 0 < H)
    (χ : (ZMod (p^H))ˣ →* Circle) (hχ : ∀ x, ∃ a : ℕ, χ x ^ (ℓ^a) = 1) :
    ∃ ξ : (ZMod p)ˣ →* Circle, ∀ x, χ x = ξ (ZMod.unitsMap (dvd_pow_self p hh.ne') x) := by
  letI : NeZero (p^H) := ⟨(pow_pos hp.pos _).ne'⟩
  let f := ZMod.unitsMap (dvd_pow_self p hh.ne')
  choose g hg using (show Function.Surjective f from ZMod.unitsMap_surjective _)
  have he (x y) (h : f x = f y) : χ x = χ y := by
    have hv : f (x/y) = 1 := by rw [map_div,h,div_self']
    rw [← div_eq_one,← map_div]
    exact units_trivial hp hl hne hh χ hχ hv
  let ξ : (ZMod p)ˣ →* Circle :=
    { toFun := fun x => χ (g x)
      map_one' := (he _ 1 (by rw [hg,map_one])).trans (map_one χ)
      map_mul' := fun x y => (he _ (g x*g y) (by rw [hg,map_mul,hg,hg])).trans (map_mul χ _ _) }
  exact ⟨ξ,fun x => he _ _ (hg (f x)).symm⟩

end Pythagorean.Profiles

