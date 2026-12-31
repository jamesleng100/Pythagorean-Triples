import Mathlib

/-!
# Separating finitely many distinct elements of an abelian group

Use the rational circle characters supplied by the character module
and include the rational circle in the real circle.
-/

noncomputable section

namespace Pythagorean.CompactCharacters

abbrev Torus := Multiplicative (AddCircle (1 : ℝ))

def wrap : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' (AddSubgroup.zmultiples 1)

theorem continuous_wrap : Continuous wrap := AddCircle.continuous_mk' _

theorem wrap_zero (x : ℝ) : wrap x = 0 ↔ ∃ n : ℤ, (n:ℝ) = x := by
  change (x : AddCircle (1:ℝ)) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

def rational : AddCircle (1:ℚ) →+ AddCircle (1:ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1:ℚ))
    (wrap.comp (Rat.castHom ℝ).toAddMonoidHom) (by
      intro x hx
      obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      apply (wrap_zero _).mpr
      exact ⟨n,by simp [zsmul_eq_mul]⟩)

theorem rational_ne {x : AddCircle (1:ℚ)} (hx : x ≠ 0) : rational x ≠ 0 := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℚ)) x
  intro he
  change wrap (a:ℝ) = 0 at he
  obtain ⟨n,hn⟩ := (wrap_zero _).mp he
  apply hx
  change (a : AddCircle (1:ℚ)) = 0
  apply (AddCircle.coe_eq_zero_iff _).mpr
  exact ⟨n,by rw [zsmul_eq_mul,mul_one]; exact_mod_cast hn⟩

variable {G I : Type} [CommGroup G]

theorem separate {x y : G} (h : x ≠ y) : ∃ χ : G →* Torus, χ x ≠ χ y := by
  let z := Additive.ofMul (x / y)
  have hz : z ≠ 0 := fun he => h (div_eq_one.mp (congrArg Additive.toMul he))
  obtain ⟨c,hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hz
  let χ : G →* Torus := {
    toFun g := Multiplicative.ofAdd (rational (c (Additive.ofMul g)))
    map_one' := by simp
    map_mul' a b := by simp
  }
  refine ⟨χ,?_⟩
  intro he
  have hh : χ (x / y) = 1 := by rw [map_div,he,div_self']
  exact rational_ne hc (congrArg Multiplicative.toAdd hh)

theorem separate_list {f : I → G} (hf : Function.Injective f) :
    ∃ χ : G →* (I × I → Torus), Function.Injective (χ ∘ f) := by
  classical
  have h (p : I × I) : ∃ χ : G →* Torus, p.1 ≠ p.2 → χ (f p.1) ≠ χ (f p.2) := by
    by_cases hp : p.1 = p.2
    · exact ⟨1,fun hn => (hn hp).elim⟩
    obtain ⟨χ,hχ⟩ := separate (hf.ne hp)
    exact ⟨χ,fun _ => hχ⟩
  choose χ hχ using h
  refine ⟨MonoidHom.pi χ,?_⟩
  intro i j he
  by_contra hn
  exact hχ (i,j) hn (congrFun he (i,j))

end Pythagorean.CompactCharacters
