import Pythagorean.UnitKernel

/-!
# A cyclic subgroup of bounded index, uniformly including the prime two
-/

noncomputable section

namespace Pythagorean.Profiles

open Finset
open scoped Classical

variable {p H K : ℕ}

def generator (hp : p.Prime) (H : ℕ) : (ZMod (p^H))ˣ :=
  ZMod.unitOfCoprime (1+p^2) ((hp.coprime_iff_not_dvd.mpr fun h =>
    hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self p (by decide : 2 ≠ 0))).mpr h)).symm.pow_right H)

theorem generator_order (hp : p.Prime) (hh : 2 ≤ H) :
    orderOf (generator hp H) = p^(H-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [add_comm 2 n,Nat.add_sub_cancel,← orderOf_units,generator,ZMod.coe_unitOfCoprime]
  have h₁ : ¬ (p:ℤ) ∣ 1 := by
    intro h
    exact hp.ne_one (by simpa using Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h)
  have ht := ZMod.orderOf_one_add_mul_prime_pow hp 2 (by decide)
    (by have := hp.two_le; omega) 1 h₁ n
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Int.cast_one,mul_one] using ht

theorem reduce_generator (hp : p.Prime) (hk : K ≤ H) :
    ZMod.unitsMap (pow_dvd_pow p hk) (generator hp H) = generator hp K := by
  apply Units.ext
  rw [ZMod.unitsMap_val,generator,generator,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast (pow_dvd_pow p hk)]

theorem generator_two (hp : p.Prime) : generator hp 2 = 1 := by
  apply Units.ext
  rw [generator,ZMod.coe_unitOfCoprime,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,
    add_zero,Units.val_one]

theorem kernel_powers (hp : p.Prime) (hh : 2 ≤ H)
    (x : (ZMod (p^H))ˣ) (hx : ZMod.unitsMap (pow_dvd_pow p hh) x = 1) :
    ∃ k : ℕ, generator hp H ^ k = x := by
  letI : NeZero (p^H) := ⟨(pow_pos hp.pos _).ne'⟩
  let g := generator hp H
  let f := ZMod.unitsMap (pow_dvd_pow p hh)
  have hg : Subgroup.zpowers g ≤ f.ker :=
    Subgroup.zpowers_le.mpr ((reduce_generator hp hh).trans (generator_two hp))
  have hc : Fintype.card (Subgroup.zpowers g) = Fintype.card f.ker := by
    rw [Fintype.card_zpowers,← Nat.card_eq_fintype_card]
    exact (generator_order hp hh).trans (units_kernel hp (by decide) hh).symm
  let e := Fintype.equivOfCardEq hc
  have hs : Function.Surjective (Subgroup.inclusion hg) :=
    (Finite.injective_iff_surjective_of_equiv e).mp (Subgroup.inclusion_injective hg)
  obtain ⟨y,hy⟩ := hs ⟨x,hx⟩
  have hv : y.val = x := congrArg Subtype.val hy
  have hmem : x ∈ Subgroup.zpowers g := by rw [← hv]; exact y.property
  obtain ⟨k,_,hk⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hmem)
  exact ⟨k,hk⟩

theorem unit_split (hp : p.Prime) (hh : 2 ≤ H) :
    ∃ (rep : (ZMod (p^2))ˣ → (ZMod (p^H))ˣ) (e : (ZMod (p^H))ˣ → ℕ),
      ∀ x, x = rep (ZMod.unitsMap (pow_dvd_pow p hh) x) * generator hp H ^ e x := by
  letI : NeZero (p^H) := ⟨(pow_pos hp.pos _).ne'⟩
  let f := ZMod.unitsMap (pow_dvd_pow p hh)
  choose rep hr using (show Function.Surjective f from ZMod.unitsMap_surjective _)
  have he (x) : ∃ k : ℕ, generator hp H ^ k = x / rep (f x) := by
    refine kernel_powers hp hh _ ?_
    change f (x / rep (f x)) = 1
    rw [map_div,hr,div_self']
  choose e he using he
  exact ⟨rep,e,fun x => by rw [he,mul_comm,div_mul_cancel]⟩

end Pythagorean.Profiles

