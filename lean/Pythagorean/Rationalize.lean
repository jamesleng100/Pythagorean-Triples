import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Data.Countable.Basic

/-!
# Rationalization of a countable abelian group

Use the localization API only at the map into the tensor product.
This gives actual positive integer denominators, including in the
presence of torsion, and a precise criterion for injectivity.
-/

noncomputable section

namespace Pythagorean.Labels

open TensorProduct
open scoped nonZeroDivisors

abbrev SpanQ (M : Type) [AddCommGroup M] := ℚ ⊗[ℤ] M

variable {M : Type} [AddCommGroup M]

def embedQ (M : Type) [AddCommGroup M] : M →ₗ[ℤ] SpanQ M := TensorProduct.mk ℤ ℚ M 1

private theorem abs_smul (c : ℤ) (x : M) :
    c.natAbs • x = c • x ∨ c.natAbs • x = -(c • x) := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
  rcases le_total 0 c with h | h
  · exact Or.inl (by rw [abs_of_nonneg h])
  · exact Or.inr (by rw [abs_of_nonpos h,neg_smul])

theorem embedQ_clears (x : SpanQ M) : ∃ n : ℕ, 0 < n ∧ ∃ a : M, n • x = embedQ M a := by
  obtain ⟨⟨a,c⟩,he⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) x
  change c.val • x = embedQ M a at he
  have hc : c.val ≠ 0 := nonZeroDivisors.ne_zero c.property
  refine ⟨c.val.natAbs,Int.natAbs_pos.mpr hc,?_⟩
  rcases abs_smul c.val x with h | h
  · exact ⟨a,h.trans he⟩
  · exact ⟨-a,by rw [h,he,map_neg]⟩

theorem embedQ_eq {x y : M} (h : embedQ M x = embedQ M y) :
    ∃ n : ℕ, 0 < n ∧ n • (x - y) = 0 := by
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).mp h
  change c.val • x = c.val • y at hc
  have he : c.val • (x-y) = 0 := by rw [smul_sub,hc,sub_self]
  refine ⟨c.val.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero c.property),?_⟩
  rcases abs_smul c.val (x-y) with h | h <;> simp [h,he]

theorem spanQ_countable (M : Type) [AddCommGroup M] [Countable M] : Countable (SpanQ M) := by
  let f : ℕ × M → SpanQ M := fun p => (p.1:ℚ)⁻¹ • embedQ M p.2
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨n,hn,a,ha⟩ := embedQ_clears x
    have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨(n,a),?_⟩
    change (n:ℚ)⁻¹ • embedQ M a = x
    rw [← ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn']
  exact hs.countable

end Pythagorean.Labels
