import Pythagorean.Proportional
import Pythagorean.Exponent
import Pythagorean.Action

/-!
# The quotient of the positive rationals by the scalar operators
-/

noncomputable section

namespace Pythagorean.Projective

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Proportional.transfer_commute {f g h j : V ≃ₗ[K] V}
    (hf : Proportional f g) (hh : Proportional h j) (hc : Commute g j) : Commute f h := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hh
  apply LinearEquiv.ext
  intro v
  rw [(ha.mul hb) v,(hb.mul ha) v,hc.eq,mul_comm a b]

structure Model (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  U : D → V ≃ₗ[K] V
  mul : ∀ q r, Proportional (U q * U r) (U (q*r))
  radical : ∀ q, (∀ r, Commute (U q) (U r)) → Proportional (U q) 1
  bounded : ∃ e : ℕ, 0 < e ∧ ∀ q, Proportional ((U q)^e) 1

namespace Model

variable (S : Model K V)

theorem one : Proportional (S.U 1) 1 := by
  have h := (Proportional.refl ((S.U 1)⁻¹)).mul (S.mul 1 1)
  rwa [one_mul,inv_mul_cancel_left,inv_mul_cancel] at h

theorem inv (q : D) : Proportional (S.U (q⁻¹)) (S.U q)⁻¹ := by
  have h := S.mul q q⁻¹
  rw [mul_inv_cancel] at h
  have e := (Proportional.refl ((S.U q)⁻¹)).mul (h.trans S.one)
  rwa [inv_mul_cancel_left,mul_one] at e

theorem div (q r : D) : Proportional (S.U q / S.U r) (S.U (q/r)) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ((Proportional.refl _).mul (S.inv r).symm).trans (S.mul _ _)

theorem pow (q : D) (e : ℕ) : Proportional ((S.U q)^e) (S.U (q^e)) := by
  induction e with
  | zero => rw [pow_zero,pow_zero]; exact S.one.symm
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (ih.mul (Proportional.refl _)).trans (S.mul _ _)

def J : Subgroup D where
  carrier := {q | Proportional (S.U q) 1}
  one_mem' := S.one
  mul_mem' {q r} hq hr := by
    have h := (S.mul q r).symm.trans (Proportional.mul hq hr)
    rwa [one_mul] at h
  inv_mem' {q} hq := by
    have h := (S.inv q).trans (Proportional.inv hq)
    rwa [inv_one] at h

abbrev η : D →* (D ⧸ S.J) := QuotientGroup.mk' S.J

theorem kernel (q) : S.η q = 1 ↔ Proportional (S.U q) 1 :=
  QuotientGroup.eq_one_iff _

theorem equiv (q r) : S.η q = S.η r ↔ Proportional (S.U q) (S.U r) := by
  rw [← div_eq_one,← map_div,S.kernel]
  constructor
  · intro h
    have hh := ((S.div _ _).trans h).mul (Proportional.refl (S.U r))
    rwa [div_mul_cancel,one_mul] at hh
  · intro h
    have hh := (S.div q r).symm.trans (h.div (Proportional.refl _))
    rwa [div_self'] at hh

theorem bounded_quotient : Recovery.BoundedExponent (D ⧸ S.J) := by
  obtain ⟨e,he,h⟩ := S.bounded
  refine ⟨e,he,?_⟩
  intro x
  obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective S.J x
  change S.η q ^ e = 1
  rw [← map_pow,S.kernel]
  exact (S.pow q e).symm.trans (h q)

end Model

end Pythagorean.Projective
