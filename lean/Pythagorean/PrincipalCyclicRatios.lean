import Pythagorean.PrincipalMultiplier

/-!
# A bounded local period gives a bounded multiplier list
-/

noncomputable section

namespace Pythagorean.Principal

open Set
open scoped Classical

variable {G X : Type} [CommGroup G] [Fintype X] {g : G}
    {U R : X → G} {B q : ℕ} {ε : ℝ}

def FewModulo (U R : X → G) (g : G) (B : ℕ) (ε : ℝ) :=
  ∃ s : Finset G, s.card ≤ B ∧
    empirical (@id X) {x | ¬ ∃ y ∈ s, ∃ n : ℕ, U x / R x = y*g^n} ≤ ε

theorem few_of_period (hp : 0 < q) (hg : g^q = 1)
    (h : FewModulo U R g B ε) : FewRatios U R (B*q) ε := by
  obtain ⟨s,hs,he⟩ := h
  let f := fun x : G × ℕ => x.1 * g^x.2
  let W := s ×ˢ Finset.range q
  refine ⟨W.image f,Finset.card_image_le.trans ?_,?_⟩
  · unfold W
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_right _ hs
  refine le_trans ((empirical (@id X)).mono ?_) he
  rintro x hx ⟨y,hy,n,hn⟩
  apply hx
  have hq : g^n = g^(n%q) := by
    calc
      g^n = g^(n%q+q*(n/q)) := by rw [Nat.mod_add_div]
      _ = g^(n%q) := by rw [pow_add,pow_mul,hg,one_pow,mul_one]
  exact Finset.mem_image.mpr ⟨(y,n%q),Finset.mem_product.mpr
    ⟨hy,Finset.mem_range.mpr (Nat.mod_lt _ hp)⟩,by rw [hn,hq]; rfl⟩

end Pythagorean.Principal

