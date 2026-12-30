import Pythagorean.ArithRelation

/-!
# Testing finite defect by equality of error values
-/

noncomputable section

namespace Pythagorean.Labels

open Set

variable {H G : Type} [Group H] [Group G] {f : D → H} {g : D → G}

def errorValue (f : D → H) (p : D × D) : H :=
  (f p.1 * f p.2)⁻¹ * f (p.1*p.2)

theorem finiteDefect_iff : FiniteDefect f ↔ (range (errorValue f)).Finite := by
  classical
  constructor
  · rintro ⟨B,hB⟩
    apply B.finite_toSet.subset
    rintro _ ⟨⟨q,r⟩,rfl⟩
    obtain ⟨e,he,hh⟩ := hB q r
    change (f q * f r)⁻¹ * f (q*r) ∈ B
    rw [hh,inv_mul_cancel_left]
    exact he
  · intro h
    refine ⟨h.toFinset,fun q r => ⟨_,h.mem_toFinset.mpr ⟨(q,r),rfl⟩,?_⟩⟩
    exact (mul_inv_cancel_left _ _).symm

theorem FiniteDefect.transfer (h : FiniteDefect f)
    (he : ∀ p q, errorValue f p = errorValue f q → errorValue g p = errorValue g q) :
    FiniteDefect g := by
  classical
  let j := Function.invFun (errorValue f)
  apply finiteDefect_iff.mpr
  apply ((finiteDefect_iff.mp h).image fun v => errorValue g (j v)).subset
  rintro _ ⟨p,rfl⟩
  refine ⟨_,⟨p,rfl⟩,?_⟩
  exact he _ _ (Function.invFun_eq ⟨p,rfl⟩)

end Pythagorean.Labels
