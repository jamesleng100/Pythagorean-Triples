import Pythagorean.PrincipalLift
import Pythagorean.PrincipalJointLimit
import Pythagorean.PrincipalOrder

/-!
# A single finite group for the fixed-prime profile
-/

noncomputable section

namespace Pythagorean.Principal

open Filter Concentration Sieve
open scoped Classical

variable {ι F : Type} [CommGroup F] {P : Ultrafilter ι} {T : ι → Scheme} {k : ι → ℕ}

def FixedPrimes (P : Ultrafilter ι) (T : ι → Scheme) (k : ι → ℕ)
    (f : ∀ n, F →* (T n).LabelsAt (k n)) (u : ℕ → F) :=
  (∀ᶠ n in (P : Filter ι), Function.Injective (f n)) ∧
    Sparse {p | ¬ ∀ᶠ n in (P : Filter ι),
      (T n).project (k n) (posNat p) = f n (u p)}

theorem stabilize (P : Ultrafilter ι) {N : ι → ℕ} (hn : ∀ n, 0 < N n)
    (ht : Tendsto N P atTop) {α : ℝ} (ha : 0 < α) (h : ∀ n, atoms (N n) (T n) (k n) α) :
    ∃ (F : Type) (_ : CommGroup F) (_ : Finite F) (f : ∀ n, F →* (T n).LabelsAt (k n))
      (u : ℕ → F), FixedPrimes P T k f u := by
  let H := fun n => (T n).joint (k n)
  obtain ⟨F,hF,hout⟩ := joint_limit_atoms P hn ht ha h
  obtain ⟨f,hf,hu⟩ := lift_finite_group P H F
  let u := fun p : ℕ => if hp : limitMap P H (posNat p) ∈ F then
    (⟨_,hp⟩ : F) else 1
  refine ⟨F,inferInstance,hF,f,u,hf,hout.mono ?_⟩
  intro p hp
  by_contra hh
  apply hp
  apply hu (posNat p) (u p)
  simp only [u,dif_pos (show limitMap P H (posNat p) ∈ F from not_not.mp hh)]

variable [Finite F] {f : ∀ n, F →* (T n).LabelsAt (k n)} {u : ℕ → F}

theorem rational_limits (h : FixedPrimes P T k f u) (ht : ∀ n, T n ∈ models ℚ)
    (x : F) : x = 1 := by
  obtain ⟨n,hn⟩ := h.1.exists
  have he : (Nat.card F:ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := F)).ne'
  apply hn
  rw [map_one]
  apply joint_root (ht n) he
  rw [← map_pow,pow_card_eq_one',map_one]

omit [Finite F] in
theorem prime_limits {p : ℕ} [Fact p.Prime] (h : FixedPrimes P T k f u)
    (ht : ∀ n, T n ∈ models (ZMod p)) (x : F) : ∃ b : ℕ, x^(p^b) = 1 := by
  obtain ⟨n,hn⟩ := h.1.exists
  obtain ⟨b,hb⟩ := project_p_power (ht n) (f n x)
  exact ⟨b,hn (by rw [map_pow,map_one,hb])⟩

end Pythagorean.Principal

