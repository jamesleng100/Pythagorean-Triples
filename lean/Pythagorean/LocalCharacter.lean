import Pythagorean.PrimeProfile
import Pythagorean.Spectrum

/-!
# Local continuity and finite-image characters

A neighbourhood of 1 is specified by an ordinary rational window
and a congruence to 1 at a finite modulus. Finite-image characters
continuous for these neighbourhoods are eventually periodic at primes.
-/

noncomputable section

namespace Pythagorean.Spectrum

open Set

def Window (d e a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ b.Coprime d ∧ a ≡ b [MOD d] ∧
    e*a ≤ (e+1)*b ∧ e*b ≤ (e+1)*a

def LocalCharacter (χ : D →* Circle) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d e : ℕ, 0 < d ∧
    ∀ a b : ℕ, Window d e a b → ‖(χ (posNat a / posNat b) : ℂ) - 1‖ < ε

theorem finite_gap {χ : D →* Circle} (h : (range χ).Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : D, ‖(χ q:ℂ) - 1‖ < ε → χ q = 1 := by
  let A := (fun z : Circle => (z : ℂ)) '' range χ \ {1}
  have hc : IsClosed A := ((h.image _).sdiff).isClosed
  have h₁ : (1:ℂ) ∈ Aᶜ := fun hh => hh.2 rfl
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ h₁
  refine ⟨ε,hε,fun q hq => ?_⟩
  have hh : (χ q:ℂ) ∈ Metric.ball 1 ε := by rwa [Metric.mem_ball,dist_eq_norm]
  by_contra hn
  exact hb hh ⟨⟨χ q,⟨q,rfl⟩,rfl⟩,fun e => hn (Subtype.ext e)⟩

theorem profile_of_equal {G : Type} [CommGroup G] (χ : D →* G) (N : ℕ)
    (h : ∀ p q : ℕ, p.Prime → q.Prime → primeIndex N p = primeIndex N q →
      χ (posNat p) = χ (posNat q)) : PeriodicPrimes χ := by
  classical
  let E := fun k => ∃ p : ℕ, p.Prime ∧ primeIndex N p = k
  let c := fun k => if h : E k then χ (posNat h.choose) else 1
  refine ⟨N,c,fun p hp => ?_⟩
  have hh : E (primeIndex N p) := ⟨p,hp,rfl⟩
  unfold c
  rw [dif_pos hh]
  exact h _ _ hp hh.choose_spec.1 hh.choose_spec.2.symm

theorem periodic_of_step {G : Type} [CommGroup G] {χ : D →* G} {d e : ℕ} (hd : 0 < d)
    (h : ∀ a b, Window d e a b → χ (posNat a) = χ (posNat b)) :
    PeriodicPrimes χ := by
  let N := (e+2)*d - 1
  have hn : N+1 = (e+2)*d := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have ha : d ≤ N := by nlinarith [show N+1 = (e+2)*d from hn]
  have hb : e*d ≤ N := by nlinarith [show N+1 = (e+2)*d from hn]
  have he (p : ℕ) (hp : p.Prime) (hN : N < p) (k : ℕ) :
      χ (posNat (p+d*k)) = χ (posNat p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      refine Eq.trans (h _ _ ?_) ih
      have hu : p+d*k ≡ p [MOD d] := by simp [Nat.ModEq,Nat.add_mod]
      have hc : (p+d*k).Coprime d := by
        rw [Nat.coprime_iff_gcd_eq_one,hu.gcd_eq]
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd (by omega))
      refine ⟨by omega,by omega,hc,?_,?_,?_⟩
      · simp [Nat.ModEq,Nat.add_mod]
      · rw [Nat.mul_add,Nat.add_mul,one_mul]
        omega
      · exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_right _ _)
  have hl (p q) (hp : Nat.Prime p) (hN : N < p) (hle : p ≤ q)
      (hm : p ≡ q [MOD N+1]) : χ (posNat p) = χ (posNat q) := by
    have hmod : p ≡ q [MOD d] :=
      hm.of_dvd (hn.symm ▸ dvd_mul_left d (e+2))
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    rw [show q = p+d*k by omega]
    exact (he p hp hN k).symm
  apply profile_of_equal χ N
  intro p q hp hq hi
  unfold primeIndex at hi
  split at hi <;> split at hi
  · have hh := congrArg Fin.val (Sum.inl.inj hi)
    exact congrArg (fun p => χ (posNat p)) hh
  · contradiction
  · contradiction
  · have hm : p ≡ q [MOD N+1] := congrArg Fin.val (Sum.inr.inj hi)
    rcases le_total p q with hle | hle
    · exact hl p q hp (by omega) hle hm
    · exact (hl q p hq (by omega) hle hm.symm).symm

theorem LocalCharacter.periodic {χ : D →* Circle} (hl : LocalCharacter χ)
    (h : (range χ).Finite) : PeriodicPrimes χ := by
  obtain ⟨ε,hε,he⟩ := finite_gap h
  obtain ⟨d,e,hd,hh⟩ := hl ε hε
  apply periodic_of_step (e := e) hd
  intro a b hab
  have h₁ := he _ (hh a b hab)
  rw [map_div,div_eq_one] at h₁
  exact h₁

end Pythagorean.Spectrum
