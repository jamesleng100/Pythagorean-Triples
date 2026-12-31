import Pythagorean.PrincipalTree
import Pythagorean.PrincipalLayers

/-!
# Congruence of orbit values and affineness at the next level
-/

noncomputable section

namespace Pythagorean.Principal

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} {k : ℕ} {η : D →* Rˣ} {x y z : D}

def orbit (η : D →* Rˣ) (v : M) (q : D) := (η q : R) • v

theorem orbit_mul (η : D →* Rˣ) (v : M) (a b : D) :
    orbit η v (a*b) = (η a:R) • orbit η v b := by
  rw [orbit,map_mul,Units.val_mul,mul_smul]
  rfl

def stabilizes (η : D →* Rˣ) (v : M) (W : Submodule R M) : Subgroup D where
  carrier := {a | orbit η v a - v ∈ W}
  one_mem' := by simp [orbit]
  mul_mem' := by
    intro a b ha hb
    change orbit η v (a*b) - v ∈ W
    rw [orbit_mul]
    have he := W.add_mem (W.smul_mem (η a:R) (show orbit η v b - v ∈ W from hb))
      (show (η a:R) • v - v ∈ W from ha)
    rwa [smul_sub,sub_add_sub_cancel] at he
  inv_mem' := by
    intro a ha
    change orbit η v a⁻¹ - v ∈ W
    rw [← use_unit W (η a),smul_sub,← orbit_mul,mul_inv_cancel]
    have h : orbit η v 1 = v := by simp [orbit]
    rw [h]
    simpa only [neg_sub,orbit] using W.neg_mem (show orbit η v a - v ∈ W from ha)

theorem stabilizes_iff (η : D →* Rˣ) (v : M) (W : Submodule R M) (a b : D) :
    Same (stabilizes η v W) a b ↔ orbit η v a - orbit η v b ∈ W := by
  change orbit η v (a/b) - v ∈ W ↔ _
  rw [← use_unit W (η b),smul_sub,← orbit_mul,show b * (a/b) = a by rw [mul_comm,div_mul_cancel]]
  rfl

theorem orbit_affine (h : ∀ q, (η q:R)-1 ∈ J) (v : M)
    (hz : Same (stabilizes η v (layer M J k)) z y) (x : D) :
    orbit η v (x / y * z) - (orbit η v x - orbit η v y + orbit η v z) ∈
      layer M J (k+1) := by
  have hd := increment_mem (h (x/y)) ((stabilizes_iff _ _ _ _ _).mp hz)
  rw [smul_sub,← orbit_mul,← orbit_mul,div_mul_cancel] at hd
  convert hd using 1
  abel

theorem same_product {G : Type} [CommGroup G] {H : Subgroup G} {a b c d : G}
    (h : Same H a c) (h' : Same H b d) : Same H (a*b) (c*d) := by
  unfold Same
  rw [mul_div_mul_comm]
  exact H.mul_mem h h'

theorem cancel_partner {G : Type} [CommGroup G] {H : Subgroup G} {a b c d : G}
    (h : Same H (a*b) (c*d)) (h' : Same H b d) : Same H a c := by
  have he := h.trans (same_product (Same.refl H c) h'.symm)
  simpa only [Same,mul_div_mul_right_eq_div] using he

end Pythagorean.Principal

