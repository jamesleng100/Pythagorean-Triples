import Pythagorean.PrincipalTruncate

/-!
# Nilpotent models preserving the entire sampled interval

Every relevant unit is one plus a nilpotent. The ideal generated
by the finitely many increments is nilpotent in the original ring.
No quotient of the ring or module is needed here.
-/

noncomputable section

namespace Pythagorean.Principal

open scoped Classical

variable {R : Type} [CommRing R]

def unitsAt (J : Ideal R) : Subgroup Rˣ where
  carrier := {g | (g : R) - 1 ∈ J}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (↑(g*h) : R) - 1 ∈ J
    rw [Units.val_mul,show (g:R)*h-1 = ((g:R)-1) + (g:R)*((h:R)-1) by ring]
    exact J.add_mem hg (J.mul_mem_left _ hh)
  inv_mem' := by
    intro g hg
    change (↑(g⁻¹) : R) - 1 ∈ J
    have he : (↑(g⁻¹) : R) - 1 = -(↑(g⁻¹) : R) * ((g:R)-1) := by
      rw [neg_mul,mul_sub,Units.inv_mul,mul_one]
      abel
    rw [he]
    exact J.mul_mem_left _ hg

theorem nil_span (s : Finset R) (h : ∀ x ∈ s, IsNilpotent x) :
    ∃ k : ℕ, Ideal.span (s : Set R) ^ k = ⊥ := by
  have hr : Ideal.span (s : Set R) ≤ (⊥ : Ideal R).radical := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨n,hn⟩ := h x hx
    exact ⟨n,by rw [hn]; exact Submodule.zero_mem _⟩
  obtain ⟨k,hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr ⟨s,rfl⟩
  exact ⟨k,le_bot_iff.mp hk⟩

theorem finite_model (η : D →* Rˣ) (hn : ∀ q, IsNilpotent ((η q:R)-1)) (N : ℕ) :
    ∃ (J : Ideal R) (k : ℕ) (f : D →* Rˣ), J ^ k = ⊥ ∧
      (∀ q, (f q:R)-1 ∈ J) ∧ ∀ n ≤ N, f (posNat n) = η (posNat n) := by
  let s := (Finset.range (N+1)).image fun n => (η (posNat n):R)-1
  obtain ⟨k,hk⟩ := nil_span s (by
    intro x hx
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
    exact hn _)
  let J := Ideal.span (s : Set R)
  have he (n : ℕ) (h : n ≤ N) : η (posNat n) ∈ unitsAt J :=
    Ideal.subset_span (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨f,hf,hm⟩ := truncate η N _ he
  exact ⟨J,k,f,hk,hf,hm⟩

end Pythagorean.Principal

