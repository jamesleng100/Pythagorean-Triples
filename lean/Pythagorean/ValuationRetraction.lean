import Mathlib

/-!
# Retracting one element of infinite order into an algebraically closed field
-/

noncomputable section

namespace Pythagorean.Local

variable {G K : Type} [CommGroup G] [Field K] [IsAlgClosed K]

theorem roots_divisible (K : Type) [Field K] [IsAlgClosed K] :
    Nonempty (DivisibleBy (Additive Kˣ) ℤ) := by
  let hn : DivisibleBy (Additive Kˣ) ℕ := by
    apply divisibleByOfSMulRightSurj
    intro n h a
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a.toMul:K) (Nat.pos_of_ne_zero h)
    have he : z ≠ 0 := by
      intro he'
      rw [he',zero_pow h] at hz
      exact a.toMul.ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z he),?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    change (↑((Units.mk0 z he)^n):K) = _
    rw [Units.val_pow]
    exact hz
  exact ⟨AddGroup.divisibleByIntOfDivisibleByNat _⟩

theorem extend_element (a : Kˣ) {x : G} (hx : ¬ IsOfFinOrder x) :
    ∃ φ : G →* Kˣ, φ x = a := by
  obtain ⟨hd⟩ := roots_divisible K
  let ι := zmultiplesHom (Additive G) (Additive.ofMul x)
  let f := zmultiplesHom (Additive Kˣ) (Additive.ofMul a)
  have hi : Function.Injective ι := by
    intro i j h
    exact (injective_zpow_iff_not_isOfFinOrder.mpr hx) (congrArg Additive.toMul h)
  obtain ⟨l,hl⟩ := (Module.Baer.of_divisible (Additive Kˣ)).extension_property_addMonoidHom ι hi f
  let φ : G →* Kˣ := {
    toFun g := (l (Additive.ofMul g)).toMul
    map_one' := congrArg Additive.toMul l.map_zero
    map_mul' g h := congrArg Additive.toMul (l.map_add (Additive.ofMul g) (Additive.ofMul h))
  }
  have he : l (ι 1) = f 1 := DFunLike.congr_fun hl 1
  simp only [ι,f,zmultiplesHom_apply,one_zsmul] at he
  exact ⟨φ,congrArg Additive.toMul he⟩

end Pythagorean.Local

