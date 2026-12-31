import Pythagorean.PrincipalModels
import Pythagorean.PrincipalKernel
import Pythagorean.PrincipalEvaluate

/-!
# Torsion in the effective joint group

The geometric sum is invertible whenever its length is nonzero in
the ground field. In characteristic p every label has p-power order.
-/

noncomputable section

namespace Pythagorean.Principal

open Polynomial Finset Gaussian
open scoped Classical

variable {K R M : Type} [Field K] [CommRing R] [AddCommGroup M] [Module R M]
    {T : Scheme} {k n : ℕ}

theorem geometric_unit [Algebra K R] {g : R} (hg : IsNilpotent (g-1)) (hn : (n:K) ≠ 0) :
    IsUnit (∑ i ∈ range n, g^i) := by
  let Q : K[X] := ∑ i ∈ range n, X^i
  have he : Q.eval 1 = n := by simp [Q,eval_finsetSum]
  have hu := unit_aeval hg (show Q.eval 1 ≠ 0 by rwa [he])
  simpa only [Q,map_sum,map_pow,aeval_X] using hu

theorem local_nil {J : Ideal R} (hj : ∃ h : ℕ, J^h = ⊥) {x : R} (hx : x ∈ J) :
    IsNilpotent x := by
  obtain ⟨h,hh⟩ := hj
  have he := Ideal.pow_mem_pow hx h
  rw [hh,Ideal.mem_bot] at he
  exact ⟨h,he⟩

theorem root_stabilizes [Algebra K R] {η : D →* Rˣ} {x : D}
    (hn : (n:K) ≠ 0) (hg : IsNilpotent ((η x:R)-1)) (v : M) (W : Submodule R M)
    (hx : x^n ∈ stabilizes η v W) : x ∈ stabilizes η v W := by
  change (η (x^n):R) • v - v ∈ W at hx
  rw [map_pow,Units.val_pow_eq_pow_val] at hx
  have hh : ((η x:R)^n - 1) • v ∈ W := by rw [sub_smul,one_smul]; exact hx
  obtain ⟨u,hu⟩ := geometric_unit hg hn
  rw [← geom_sum_mul,← hu,mul_smul,use_unit,sub_smul,one_smul] at hh
  exact hh

theorem joint_root (h : T ∈ models K) (hn : (n:K) ≠ 0) (x : T.LabelsAt k) (hx : x^n = 1) :
    x = 1 := by
  obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective (T.joint k) x
  rw [← map_pow] at hx
  have hh := (QuotientGroup.eq_one_iff _).mp hx
  apply (QuotientGroup.eq_one_iff _).mpr
  obtain ⟨R,M,_,_,_,_,J,hJ,η,hη,c,v,rfl⟩ := h
  apply Subgroup.mem_iInf.mpr
  intro i
  exact root_stabilizes hn (local_nil hJ (hη q)) (v i.1) (layer M J k)
    (Subgroup.mem_iInf.mp hh i)

theorem project_p_power {p : ℕ} [Fact p.Prime] (h : T ∈ models (ZMod p)) (x : T.LabelsAt k) :
    ∃ b : ℕ, x^(p^b) = 1 := by
  obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective (T.joint k) x
  obtain ⟨R,M,_,_,_,_,J,hJ,η,hη,c,v,rfl⟩ := h
  obtain ⟨b,hb⟩ := local_nil hJ (hη q)
  have hp : b ≤ p^b := (Nat.lt_two_pow_self (n := b)).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  have he : (η q:R)^(p^b)-1 = 0 := by
    have hid : (X - 1 : (ZMod p)[X]) ^ (p^b) = X^(p^b)-1 := by
      rw [sub_pow_char_pow_of_commute p b (Commute.one_right _),one_pow]
    have hh := congrArg (aeval (η q:R)) hid
    simp only [map_pow,map_sub,map_one,aeval_X] at hh
    rw [← hh]
    exact pow_eq_zero_of_le hp hb
  refine ⟨b,?_⟩
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_iInf.mpr
  intro i
  change (η (q^(p^b)):R) • v i.1 - v i.1 ∈ layer M J k
  rw [map_pow,Units.val_pow_eq_pow_val,sub_eq_zero.mp he,one_smul,sub_self]
  exact Submodule.zero_mem _

end Pythagorean.Principal

