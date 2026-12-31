import Pythagorean.TwoSamples
import Pythagorean.DefectRange

/-!
# The two possible scalar weights in the commuting equation

The base field is the rationals with the square character, or a prime
field with the trivial character. We keep both cases in one statement.
-/

noncomputable section

namespace Pythagorean.Commuting

open Labels

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R]

structure SquareLaw (w : D →* Kˣ) : Prop where
  separate : Function.Injective w
  identity : ∀ p : Param, lhs w p + rhs w p = 1

def square : D →* ℚˣ where
  toFun q := Units.mk0 (q.val ^ 2) (pow_ne_zero _ q.property.ne')
  map_one' := Units.ext (one_pow 2)
  map_mul' x y := Units.ext (mul_pow x.val y.val 2)

theorem square_law : SquareLaw square := by
  constructor
  · intro q r he
    have hh : q.val^2 = r.val^2 := congrArg Units.val he
    apply Subtype.ext
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact h
    · linarith [q.property,r.property]
  · intro p
    change (legOne p).val^2 + (legTwo p).val^2 = 1
    have h₁ : (legOne p).val = p.first / (p.third:ℚ) := by
      change (posNat p.first).val / (posNat p.third).val = _
      rw [posNat_val p.first_pos,posNat_val p.third_pos]
    have h₂ : (legTwo p).val = p.second / (p.third:ℚ) := by
      change (posNat p.second).val / (posNat p.third).val = _
      rw [posNat_val p.second_pos,posNat_val p.third_pos]
    have h₃ : (p.first:ℚ)^2 + (p.second:ℚ)^2 = (p.third:ℚ)^2 := by exact_mod_cast p.identity
    rw [h₁,h₂,div_pow,div_pow,← add_div,h₃,div_self]
    have := p.third_pos
    positivity

def scalar (R : Type) [CommRing R] [Algebra K R] (w : D →* Kˣ) : D →* Rˣ :=
  (Units.map (algebraMap K R).toMonoidHom).comp w

theorem scalar_val (w : D →* Kˣ) (q : D) :
    (scalar R w q : R) = algebraMap K R (w q) := rfl

def deform (g : D → Rˣ) (w : D →* Kˣ) (q : D) := g q / scalar R w q

theorem deform_mul (g : D → Rˣ) (w : D →* Kˣ) (q : D) :
    (deform g w q : R) * (scalar R w q : R) = g q := by
  rw [← Units.val_mul,deform,div_mul_cancel]

theorem finite_change {g : D → Rˣ} (h : FiniteDefect g) (w : D →* Kˣ) :
    FiniteDefect (deform g w) := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun q r => ?_⟩
  obtain ⟨b,hb,he⟩ := hB q r
  refine ⟨b,hb,?_⟩
  unfold deform
  rw [he,map_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

abbrev residue (J : Ideal R) := Units.map (Ideal.Quotient.mk J).toMonoidHom

theorem reduce_scalar (J : Ideal R) (w : D →* Kˣ) (q : D) :
    residue J (scalar R w q) = scalar (R ⧸ J) w q := by
  apply Units.ext
  rfl

theorem reduce_deform (J : Ideal R) (g : D → Rˣ) (w : D →* Kˣ) (q : D) :
    residue J (deform g w q) = deform (fun r => residue J (g r)) w q := by
  rw [deform,map_div,reduce_scalar]
  rfl

end Pythagorean.Commuting

