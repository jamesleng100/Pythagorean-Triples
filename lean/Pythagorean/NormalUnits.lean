import Pythagorean.AdditiveInput
import Pythagorean.RegularMinors

/-!
# Dividing both terms by the common target unit
-/

noncomputable section

namespace Pythagorean.Commuting

open Set Labels Infinitesimal

variable {R ι : Type} [CommRing R] [Algebra ℚ R] {u : ι → Weights}
  {P : Ultrafilter ι} {g : D → Rˣ} {E : Set Param} {a b c : Rˣ}

omit [Algebra ℚ R] in
theorem normal_product (a c x : Rˣ) :
    (c:R) * ((↑(a/c * x):R)-1) = (a:R)*x - c := by
  rw [mul_sub,mul_one,← Units.val_mul,← Units.val_mul,mul_comm c,mul_right_comm,
    div_mul_cancel]

omit [Algebra ℚ R] in
theorem normal_jacobson {x : Rˣ}
    (h : (a:R)*x - c ∈ Ideal.jacobson (⊥ : Ideal R)) :
    (↑(a/c * x):R)-1 ∈ Ideal.jacobson (⊥ : Ideal R) := by
  rw [← normal_product] at h
  have he := (Ideal.jacobson (⊥ : Ideal R)).mul_mem_left (↑(c⁻¹):R) h
  rwa [← mul_assoc,Units.inv_mul,one_mul] at he

theorem normal_identity (a b c x y : Rˣ) (p : Param)
    (h : ((a:R)*x) * lhs (scalar R square) p + ((b:R)*y) * rhs (scalar R square) p = c) :
    lhs square p • ((↑(a/c * x):R)-1) + rhs square p • ((↑(b/c * y):R)-1) = 0 := by
  rw [Algebra.smul_def,Algebra.smul_def]
  apply c.isUnit.mul_right_cancel
  change ((lhs (scalar R square) p * ((↑(a/c * x):R)-1) +
    rhs (scalar R square) p * ((↑(b/c * y):R)-1)) * (c:R)) = 0 * c
  rw [zero_mul,add_mul,mul_assoc,mul_assoc (rhs _ _),mul_comm _ (c:R),
    normal_product,mul_comm _ (c:R),normal_product]
  linear_combination h - (c:R) * (square_law.over (R := R) p)

theorem normal_forces (ht : RespectsTriangles u P) (had : AdditiveEstimate)
    (hd : FiniteDefect g)
    (h : ∀ p ∈ E, ((a:R)*lhs g p) * lhs (scalar R square) p +
      ((b:R)*rhs g p) * rhs (scalar R square) p = c)
    (hj : ∀ p ∈ E, (a:R)*lhs g p - c ∈ Ideal.jacobson (⊥ : Ideal R) ∧
      (b:R)*rhs g p - c ∈ Ideal.jacobson (⊥ : Ideal R)) :
    Rare u P (E \ {p | (a:R)*lhs g p = c ∧ (b:R)*rhs g p = c}) := by
  apply (lifting ht had hd (a/c) (b/c)).mono
  intro p hp
  have ha := hj p hp.1
  refine ⟨⟨normal_jacobson ha.1,normal_jacobson ha.2⟩,
    normal_identity a b c _ _ p (h p hp.1),?_⟩
  by_contra! hn
  have he {r s : Rˣ} (hh : r/c*s = 1) : (r:R)*s = c := by
    rw [← Units.val_mul]
    apply congrArg Units.val
    rw [div_mul_eq_mul_div] at hh
    exact div_eq_one.mp hh
  exact hp.2 ⟨he hn.1,he hn.2⟩

end Pythagorean.Commuting

