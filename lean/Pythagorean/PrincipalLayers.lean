import Pythagorean.PrincipalIdeal

/-!
# The filtration of the original module by powers of a nilpotent ideal
-/

noncomputable section

namespace Pythagorean.Principal

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} {k l : ℕ} {x : M} {g : Rˣ}

def layer (M : Type) [AddCommGroup M] [Module R M] (J : Ideal R) (k : ℕ) :
    Submodule R M := J ^ k • (⊤ : Submodule R M)

theorem layer_zero (J : Ideal R) : layer M J 0 = ⊤ := by
  rw [layer,pow_zero,one_smul]

theorem layer_end (h : J ^ k = ⊥) : layer M J k = ⊥ := by
  rw [layer,h,Submodule.bot_smul]

theorem layer_step (M : Type) [AddCommGroup M] [Module R M] (J : Ideal R) (k : ℕ) :
    layer M J (k+1) = J • layer M J k := by
  rw [layer,pow_succ',Submodule.mul_smul,layer]

theorem layer_anti (h : k ≤ l) : layer M J l ≤ layer M J k := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [layer_step]
    exact Submodule.smul_le_right.trans ih

theorem increment_mem (hg : (g:R)-1 ∈ J) (hx : x ∈ layer M J k) :
    (g:R) • x - x ∈ layer M J (k+1) := by
  rw [layer_step]
  simpa only [sub_smul,one_smul] using Submodule.smul_mem_smul hg hx

theorem use_unit (W : Submodule R M) (u : Rˣ) :
    (u:R) • x ∈ W ↔ x ∈ W := by
  refine ⟨fun h => ?_,fun h => W.smul_mem _ h⟩
  simpa only [← mul_smul,Units.inv_mul,one_smul] using W.smul_mem (↑(u⁻¹) : R) h

end Pythagorean.Principal

