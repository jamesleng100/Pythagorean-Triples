import Pythagorean.PrincipalIsolate
import Pythagorean.PrincipalModels
import Pythagorean.PrincipalKernel

/-!
# Applying the local determinant to the row on eight forms
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Equiv
open scoped Classical

def pairedTime (a : Eight → ℕ) (i : Four) := a (i,false) + a (i,true)

def augment {G : Type} [CommGroup G] (g : G) (a : Eight → ℕ) (u : Eight → G) (i : Eight) :=
  g^(a i) * u i

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {η : D →* Rˣ} {c : Four → Rˣ} {v : Four → M}

def baseUnits (η : D →* Rˣ) (c : Four → Rˣ) (u : Eight → D) (i : Four) :=
  c i * η (pair u i)

theorem cyclic_row (η : D →* Rˣ) (c : Four → Rˣ) (v : Four → M)
    (q : D) (a : Eight → ℕ) (u : Eight → D) :
    row η c v (augment q a u) =
      ∑ i, (η q:R)^(pairedTime a i) • ((baseUnits η c u i:R) • v i) := by
  apply Finset.sum_congr rfl
  intro i _
  have hp : pair (augment q a u) i = q^(pairedTime a i)*pair u i := by
    simp only [pair,augment,pairedTime,pow_add]
    ac_rfl
  simp only [term,orbit,hp,map_mul,map_pow,baseUnits,Units.val_mul,Units.val_pow_eq_pow_val,← mul_smul]
  congr 1
  ring

theorem power_stabilizes (q : D) (v : M) (d : Rˣ) (W : Submodule R M)
    {n : ℕ} (h : ((η q:R)^n-1) • ((d:R) • v) ∈ W) :
    q^n ∈ stabilizes η v W := by
  change (η (q^n):R) • v - v ∈ W
  rw [map_pow,Units.val_pow_eq_pow_val,← use_unit W d]
  rw [smul_comm,sub_smul,one_smul] at h
  exact h

set_option maxHeartbeats 550000 in
theorem cyclic_prefix {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R]
    {J : Ideal R} (hj : ∃ h : ℕ, J^h = ⊥) (hη : ∀ q, (η q:R)-1 ∈ J)
    {X : Type} {μ : Mass X} {A : Set X} {ε : ℝ} (k b : ℕ)
    {e : X → Eight → ℕ} (he : 0 ≤ ε)
    (hd : Dispersed μ A (fun x i => (pairedTime (e x) i : ZMod (p^b))) ε)
    (ha : Fintype.card (Perm Four) * ε < μ A)
    {q : D} {u : Eight → D}
    (h : ∀ x ∈ A, augment q (e x) u ∈ (tree J η hη c v).pass k) :
    q^(p^b) ∈ (tree J η hη c v).joint k := by
  obtain ⟨l,hl⟩ := hj
  have hn : IsNilpotent ((η q:R)-1) := by
    have hm := Ideal.pow_mem_pow (hη q) l
    rw [hl,Ideal.mem_bot] at hm
    exact ⟨l,hm⟩
  have hh (x : X) (hx : x ∈ A) : (∑ i, (η q:R)^(pairedTime (e x) i) •
      ((baseUnits η c u i:R) • v i)) ∈ layer M J k := by
    rw [← cyclic_row η c v q (e x) u]
    exact h x hx
  unfold Tree.joint
  apply Subgroup.mem_iInf.mpr
  intro j
  change q^(p^b) ∈ stabilizes η (v j.1) (layer M J k)
  exact power_stabilizes (η := η) (n := p^b) q (v j.1) (baseUnits η c u j.1) (layer M J k)
    (local_annihilator (p := p) (I := Four) (g := (η q:R)) (W := layer M J k)
      (v := fun i => (baseUnits η c u i:R) • v i)
      (t := fun x => pairedTime (e x)) hn b he hd ha hh j.1)

end Pythagorean.Principal

