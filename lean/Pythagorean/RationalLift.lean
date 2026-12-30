import Pythagorean.Action

/-!
# Lifting a homomorphism from the positive rationals

Choose a lift at each prime, multiply along the prime factorization,
and extend the resulting multiplicative map to positive fractions.
-/

noncomputable section

namespace Pythagorean

variable {G H : Type} [CommGroup G] [CommGroup H]

theorem ratio_exists (q : D) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ q = posNat a / posNat b := by
  obtain ⟨d,hd,h⟩ := clear_denominators ({q} : Finset D) (fun v => v.val) (fun v => v.2)
  obtain ⟨a,ha,he⟩ := h q (Finset.mem_singleton_self _)
  refine ⟨a,d,ha,hd,?_⟩
  suffices heq : q * posNat d = posNat a by rw [← heq,mul_div_cancel_right]
  rw [mul_comm]
  apply Subtype.ext
  change (posNat d).val * q.val = (posNat a).val
  rw [posNat_val hd,posNat_val ha]
  exact he

theorem extend_multiplicative (f : ℕ → G)
    (hf : ∀ m n, 0 < m → 0 < n → f (m*n) = f m * f n) :
    ∃ g : D →* G, ∀ a b : ℕ, 0 < a → 0 < b → g (posNat a / posNat b) = f a / f b := by
  choose a b ha hb hq using ratio_exists
  let g := fun q => f (a q) / f (b q)
  have h (q : D) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (he : q = posNat m / posNat n) :
      g q = f m / f n := by
    have h₀ := (div_eq_div_iff_mul_eq_mul).mp ((hq q).symm.trans he)
    rw [← posNat_mul (ha q) hn,← posNat_mul hm (hb q)] at h₀
    have hh := congrArg Subtype.val h₀
    rw [posNat_val (mul_pos (ha q) hn), posNat_val (mul_pos hm (hb q))] at hh
    have e : a q*n = m*b q := by exact_mod_cast hh
    apply div_eq_div_iff_mul_eq_mul.mpr
    rw [← hf _ _ (ha q) hn, ← hf _ _ hm (hb q),e]
  have hm (q r) : g (q*r) = g q * g r := by
    have he : q*r = posNat (a q*a r) / posNat (b q*b r) := by
      rw [posNat_mul (ha q) (ha r),posNat_mul (hb q) (hb r),← div_mul_div_comm,
        ← hq q,← hq r]
    rw [h _ _ _ (mul_pos (ha q) (ha r)) (mul_pos (hb q) (hb r)) he,
        hf _ _ (ha q) (ha r),hf _ _ (hb q) (hb r)]
    exact (div_mul_div_comm _ _ _ _).symm
  have h₁ : g 1 = 1 := by
    apply mul_left_cancel (a := g 1)
    rw [← hm,one_mul,mul_one]
  exact ⟨{toFun := g, map_one' := h₁, map_mul' := hm},fun m n h₁ h₂ => h _ _ _ h₁ h₂ rfl⟩

theorem lift_rationals (π : G →* H) (hp : Function.Surjective π) (g : D →* H) :
    ∃ f : D →* G, ∀ q, π (f q) = g q := by
  classical
  choose j hj using hp
  let k := fun n => j (g (posNat n))
  let a := fun n : ℕ => (n.primeFactorsList.map k).prod
  have hm (m n : ℕ) (h₁ : 0 < m) (h₂ : 0 < n) : a (m*n) = a m * a n := by
    have h := ((Nat.perm_primeFactorsList_mul h₁.ne' h₂.ne').map k).prod_eq
    simpa only [List.map_append,List.prod_append] using h
  have hl (l : List ℕ) (hn : 0 < l.prod) : π (l.map k).prod = g (posNat l.prod) := by
    induction l with
    | nil =>
      have h : posNat 1 = 1 := by
        apply Subtype.ext
        rw [posNat_val Nat.zero_lt_one]
        exact Nat.cast_one
      simp [h]
    | cons n l ih =>
      rw [List.prod_cons] at hn
      have hn' : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
      have hl' : 0 < l.prod := Nat.pos_of_ne_zero (by intro he; simp [he] at hn)
      rw [List.map_cons,List.prod_cons,List.prod_cons,map_mul,ih hl',posNat_mul hn' hl',map_mul]
      exact congrArg (· * g (posNat l.prod)) (hj _)
  have he (n : ℕ) (hn : 0 < n) : π (a n) = g (posNat n) := by
    have hh := hl n.primeFactorsList (by rwa [Nat.prod_primeFactorsList hn.ne'])
    rwa [Nat.prod_primeFactorsList hn.ne'] at hh
  obtain ⟨f,hf⟩ := extend_multiplicative a hm
  refine ⟨f,?_⟩
  intro q
  obtain ⟨m,n,hm,hn,rfl⟩ := ratio_exists q
  rw [hf _ _ hm hn,map_div,he _ hm,he _ hn,map_div]

end Pythagorean
