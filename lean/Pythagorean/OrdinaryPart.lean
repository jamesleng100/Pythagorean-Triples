import Pythagorean.MinimalSupport
import Pythagorean.Action

/-!
# Isolating some of the minimal primes on a nonzero multiple

Only a single separating element is needed. First multiply by a
denominator that clears a power of that element. Every prime over the
new annihilator then contains the separating element.
-/

noncomputable section

namespace Pythagorean.Commuting

open Set

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {a d : R}
  {I p : Ideal R} {x : M}

def ann (R : Type) [CommRing R] [Module R M] (x : M) : Ideal R where
  carrier := {r | r • x = 0}
  zero_mem' := zero_smul _ _
  add_mem' := by
    intro r s hr hs
    change (r+s) • x = 0
    rw [add_smul,show r • x = 0 from hr,show s • x = 0 from hs,zero_add]
  smul_mem' := by
    intro r s hs
    change (r*s) • x = 0
    rw [mul_smul,show s • x = 0 from hs,smul_zero]

theorem ann_scale (hx : Common I x) (r : R) : r ∈ ann R (d • x) ↔ r*d ∈ I := by
  change r • d • x = 0 ↔ _
  rw [hx.iff_zero,mul_smul]

theorem restrict_ann (hx : Common I x) (d : R) : I ≤ ann R (d • x) :=
  fun r h => (ann_scale hx r).mpr (I.mul_mem_right _ h)

theorem scale_at (hx : Common I x) (hp : p ∈ I.minimalPrimes) (ha : a ∈ p) :
    ∃ d : R, d • x ≠ 0 ∧ ∀ J ∈ (ann R (d • x)).minimalPrimes, a ∈ J := by
  obtain ⟨d,n,hd,he⟩ := clear_at_prime hp ha
  have hh : a^n ∈ ann R (d • x) :=
    (ann_scale hx _).mpr (by rwa [mul_comm])
  exact ⟨d,fun h => hd (hp.1.2 ((hx.iff_zero _).mpr h)),
    fun _ hJ => hJ.1.1.mem_of_pow_mem n (hJ.1.2 hh)⟩

theorem choose_distinct {X : Type} (f : D → X) (hf : (range f).Finite) :
    ∃ q r, f q = f r ∧ q ≠ r := by
  by_contra! hn
  let s := fun i : ℕ => posNat (i+1)
  have hi : Function.Injective (f ∘ s) := by
    intro i j h
    have he := congrArg Subtype.val (hn (s i) (s j) h)
    unfold s at he
    rw [posNat_val (Nat.succ_pos _),posNat_val (Nat.succ_pos _)] at he
    exact Nat.succ.inj (by exact_mod_cast he)
  exact infinite_range_of_injective hi (hf.subset fun _ ⟨i,he⟩ => ⟨_,he⟩)

end Pythagorean.Commuting

