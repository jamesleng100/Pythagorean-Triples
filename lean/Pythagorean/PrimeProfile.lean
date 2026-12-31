import Pythagorean.RationalLift

/-!
# Finite-valued characters with eventually periodic prime values
-/

noncomputable section

namespace Pythagorean.Spectrum

open Set

variable {G H : Type} [CommGroup G] [CommGroup H]

theorem hom_ext_primes {f g : D →* G} (h : ∀ p : ℕ, p.Prime → f (posNat p) = g (posNat p)) :
    f = g := by
  have he (l : List ℕ) (hl : ∀ a ∈ l, Nat.Prime a) :
      0 < l.prod ∧ f (posNat l.prod) = g (posNat l.prod) := by
    induction l with
    | nil =>
      have h₁ : posNat 1 = 1 := by
        apply Subtype.ext
        rw [posNat_val Nat.zero_lt_one]
        exact Nat.cast_one
      simp [h₁]
    | cons p l ih =>
      have hp := hl p (by simp)
      obtain ⟨hx,hy⟩ := ih fun a ha => hl a (by simp [ha])
      rw [List.prod_cons,posNat_mul hp.pos hx,map_mul,map_mul,h p hp,hy]
      exact ⟨mul_pos hp.pos hx,rfl⟩
  have hn (n : ℕ) (hn : 0 < n) : f (posNat n) = g (posNat n) := by
    have hh := (he n.primeFactorsList fun _ ha => Nat.prime_of_mem_primeFactorsList ha).2
    rwa [Nat.prod_primeFactorsList hn.ne'] at hh
  apply MonoidHom.ext
  intro q
  obtain ⟨m,n,hm,hn',rfl⟩ := ratio_exists q
  rw [map_div,map_div,hn m hm,hn n hn']

def primeIndex (d p : ℕ) : Fin (d+1) ⊕ Fin (d+1) :=
  if h : p ≤ d then .inl ⟨p,Nat.lt_succ_of_le h⟩ else
    .inr ⟨p % (d+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def PeriodicPrimes (f : D →* G) : Prop :=
  ∃ d : ℕ, ∃ c : Fin (d+1) ⊕ Fin (d+1) → G, ∀ p : ℕ, p.Prime →
    f (posNat p) = c (primeIndex d p)

theorem PeriodicPrimes.pullback {f : D →* G} {χ : G →* H} (h : PeriodicPrimes (χ.comp f))
    (hi : Function.Injective χ) : PeriodicPrimes f := by
  obtain ⟨d,c,hc⟩ := h
  refine ⟨d,Function.invFun χ ∘ c,fun p hp => ?_⟩
  rw [Function.comp_apply,← hc p hp,MonoidHom.comp_apply,Function.leftInverse_invFun hi]

theorem countable_profiles (G : Type) [CommGroup G] [Finite G] :
    {f : D →* G | PeriodicPrimes f}.Countable := by
  let A := fun d : ℕ => fun c : Fin (d+1) ⊕ Fin (d+1) → G =>
    {f : D →* G | ∀ p : ℕ, p.Prime → f (posNat p) = c (primeIndex d p)}
  have h (d c) : (A d c).Subsingleton := by
    intro f hf g hg
    exact hom_ext_primes fun p hp => (hf p hp).trans (hg p hp).symm
  have hh : (⋃ d, ⋃ c, A d c).Countable :=
    countable_iUnion fun d => countable_iUnion fun c => (h d c).countable
  refine hh.mono ?_
  rintro f ⟨d,c,hc⟩
  exact mem_iUnion₂.mpr ⟨d,c,hc⟩

end Pythagorean.Spectrum
