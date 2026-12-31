import Pythagorean.RationalLift

/-!
# Extending a finite list of multiplicative values inside a subgroup

Only primes up to the sampling bound are needed. The extension takes
all positive rationals into the prescribed subgroup.
-/

noncomputable section

namespace Pythagorean.Principal

variable {G : Type} [CommGroup G]

theorem truncate_subgroup (η : D →* G) (N : ℕ) (H : Subgroup G)
    (h : ∀ n ≤ N, η (posNat n) ∈ H) :
    ∃ f : D →* H, ∀ n ≤ N, (f (posNat n) : G) = η (posNat n) := by
  let k := fun n : ℕ => if hn : n ≤ N then (⟨η (posNat n),h n hn⟩ : H) else 1
  let a := fun n : ℕ => (n.primeFactorsList.map k).prod
  have hm (m n : ℕ) (h₁ : 0 < m) (h₂ : 0 < n) : a (m*n) = a m * a n := by
    have he := ((Nat.perm_primeFactorsList_mul h₁.ne' h₂.ne').map k).prod_eq
    simpa only [List.map_append,List.prod_append] using he
  have h₁ : posNat 1 = 1 := by
    apply Subtype.ext
    rw [posNat_val Nat.zero_lt_one]
    exact Nat.cast_one
  have hl (l : List ℕ) (hn : 0 < l.prod) (hs : ∀ p ∈ l, p ≤ N) :
      H.subtype (l.map k).prod = η (posNat l.prod) := by
    induction l with
    | nil => simp [h₁]
    | cons p l ih =>
      rw [List.prod_cons] at hn
      have hp : 0 < p := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
      have ht : 0 < l.prod := Nat.pos_of_ne_zero (by intro e; simp [e] at hn)
      rw [List.map_cons,List.prod_cons,map_mul,ih ht (fun _ ha => hs _ (by simp [ha])),
        List.prod_cons,posNat_mul hp ht,map_mul]
      simp [k,hs p (by simp)]
  obtain ⟨f,hf⟩ := extend_multiplicative a hm
  refine ⟨f,fun n hn => ?_⟩
  by_cases hp : 0 < n
  · have hs (p : ℕ) (hh : p ∈ n.primeFactorsList) : p ≤ N :=
      (Nat.le_of_dvd hp (Nat.dvd_of_mem_primeFactorsList hh)).trans hn
    have he := hl n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hp.ne']) hs
    rw [Nat.prod_primeFactorsList hp.ne'] at he
    have ht := hf n 1 hp Nat.zero_lt_one
    simp only [h₁,div_one,a,Nat.primeFactorsList_one,List.map_nil,List.prod_nil] at ht
    rw [ht]
    exact he
  simp [posNat,hp]

theorem truncate (η : D →* G) (N : ℕ) (H : Subgroup G)
    (h : ∀ n ≤ N, η (posNat n) ∈ H) :
    ∃ f : D →* G, (∀ q, f q ∈ H) ∧ ∀ n ≤ N, f (posNat n) = η (posNat n) := by
  obtain ⟨f,hf⟩ := truncate_subgroup η N H h
  exact ⟨H.subtype.comp f,fun q => (f q).property,hf⟩

end Pythagorean.Principal

