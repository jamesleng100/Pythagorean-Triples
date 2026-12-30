import Pythagorean.Escape

/-!
# Reduction of torsion to the case killed by a single prime
-/

noncomputable section

namespace Pythagorean.Labels

open Filter

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

def Surviving (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (u : ι → Weights) (P : Ultrafilter ι) (L : Finset H) (x z t : A) : Prop :=
  ¬ Rare u P (relation σ γ R L x z t)

theorem Surviving.scale (h : Surviving σ γ R u P L x z t) (n : ℕ) :
    Surviving σ γ R u P L (n • x) (n • z) (n • t) := by
  intro hr
  apply h
  apply hr.mono
  rintro p ⟨g,k,hg,hk,he⟩
  refine ⟨g,k,hg,hk,?_⟩
  rw [map_nsmul,map_nsmul,← smul_add,← smul_add,he,smul_zero]

theorem Surviving.common_order (h : Surviving σ γ R u P L x z t) (he : Escape σ γ R u P)
    (n : ℕ) (hn : n • x = 0 ∨ n • z = 0 ∨ n • t = 0) :
    n • x = 0 ∧ n • z = 0 ∧ n • t = 0 := by
  rcases he.dichotomy (h.scale n) with h₀ | h₁
  · exact h₀
  · tauto

def ExcludePrime (σ : H →* Λ) (γ : D → Λ) (R : H →* AddAut A)
    (u : ι → Weights) (P : Ultrafilter ι) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ L x z t, z ≠ 0 → p • x = 0 → p • z = 0 → p • t = 0 →
    Rare u P (relation σ γ R L x z t)

theorem Surviving.no_torsion (h : Surviving σ γ R u P L x z t) (he : Escape σ γ R u P)
    (hex : ExcludePrime σ γ R u P) (hz : z ≠ 0) (n : ℕ) (hn : 0 < n) :
    n • x ≠ 0 ∧ n • z ≠ 0 ∧ n • t ≠ 0 := by
  have hall (m : ℕ) (hm : 0 < m) : m • z ≠ 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmz
      have hm' : m ≠ 1 := by
        rintro rfl
        exact hz (by simpa using hmz)
      obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hm'
      have hk₀ : 0 < k := Nat.pos_of_ne_zero (by intro hzero; simp [hk,hzero] at hm)
      have hkm : k < m := by
        rw [hk]
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk₀
      have hkz := ih k hkm hk₀
      have h' := h.scale k
      have hpz : p • (k • z) = 0 := by rw [← mul_smul,← hk,hmz]
      obtain ⟨ha,hb,hc⟩ := h'.common_order he p (Or.inr (Or.inl hpz))
      exact h' (hex p hp _ _ _ _ hkz ha hb hc)
  have hnz := hall n hn
  exact ⟨fun hx => hnz (h.common_order he n (Or.inl hx)).2.1,hnz,
    fun ht => hnz (h.common_order he n (Or.inr (Or.inr ht))).2.1⟩

end Pythagorean.Labels
