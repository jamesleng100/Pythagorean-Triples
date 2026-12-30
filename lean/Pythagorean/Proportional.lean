import Mathlib

/-!
# Proportional invertible linear maps
-/

noncomputable section

namespace Pythagorean.Projective

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {f g h j : V ≃ₗ[K] V} {a b : Kˣ}

def Scales (f g : V ≃ₗ[K] V) (a : Kˣ) : Prop := ∀ v, f v = (a:K) • g v
def Proportional (f g : V ≃ₗ[K] V) : Prop := ∃ a : Kˣ, Scales f g a

theorem Scales.refl (f : V ≃ₗ[K] V) : Scales f f 1 := by
  intro v
  rw [Units.val_one,one_smul]

theorem Scales.symm (e : Scales f g a) : Scales g f a⁻¹ := by
  intro v
  rw [e v,Units.val_inv_eq_inv_val,inv_smul_smul₀ a.ne_zero]

theorem Scales.trans (e : Scales f g a) (e' : Scales g h b) : Scales f h (a*b) := by
  intro v
  rw [e v,e' v,smul_smul,Units.val_mul]

theorem Scales.mul (e : Scales f g a) (e' : Scales h j b) : Scales (f*h) (g*j) (a*b) := by
  intro v
  change f (h v) = (↑(a*b):K) • g (j v)
  rw [e _,e' v,map_smul,smul_smul,Units.val_mul]

theorem Scales.unique [Nontrivial V] (e : Scales f g a) (e' : Scales f g b) : a = b := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hg : g v ≠ 0 := fun he => hv (g.injective (he.trans (map_zero _).symm))
  exact Units.ext ((smul_left_injective K hg) ((e v).symm.trans (e' v)))

theorem Proportional.refl (f : V ≃ₗ[K] V) : Proportional f f := ⟨1,Scales.refl _⟩
theorem Proportional.symm (e : Proportional f g) : Proportional g f :=
  e.elim fun _ ha => ⟨_,ha.symm⟩

theorem Proportional.trans (e : Proportional f g) (e' : Proportional g h) : Proportional f h :=
  e.elim fun _ ha => e'.elim fun _ hb => ⟨_,ha.trans hb⟩

theorem Proportional.mul (e : Proportional f g) (e' : Proportional h j) :
    Proportional (f*h) (g*j) := e.elim fun _ ha => e'.elim fun _ hb => ⟨_,ha.mul hb⟩

theorem Proportional.inv (e : Proportional f g) : Proportional f⁻¹ g⁻¹ := by
  have h := (Proportional.refl f⁻¹).mul (e.symm.mul (Proportional.refl g⁻¹))
  rwa [mul_inv_cancel,mul_one,inv_mul_cancel_left] at h

theorem Proportional.div (e : Proportional f g) (e' : Proportional h j) :
    Proportional (f/h) (g/j) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact e.mul e'.inv

theorem Proportional.commutes (e : Proportional f 1) (g : V ≃ₗ[K] V) : Commute f g := by
  obtain ⟨a,ha⟩ := e
  apply LinearEquiv.ext
  intro v
  change f (g v) = g (f v)
  rw [ha _,ha v,map_smul]
  rfl

end Pythagorean.Projective
