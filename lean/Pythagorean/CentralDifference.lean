import Pythagorean.OperatorEscape
import Pythagorean.CentralProblem

/-!
# Removing torsion from a central commutator equation

Equality on the rationalized middle label gives a torsion difference.
By prime exclusion the difference vanishes on the original tuple.
-/

noncomputable section

namespace Pythagorean.Labels

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {R : H →* AddAut A} {l m : D → H} {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

theorem Active.prime_multiple (hs : Active F u P x z t) (he : OperatorEscape F u P)
    (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) (h : n • z = 0) :
    ∃ p k : ℕ, Nat.Prime p ∧ k • z ≠ 0 ∧ p • (k • x) = 0 ∧
      p • (k • z) = 0 ∧ p • (k • t) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h₁ : n ≠ 1 := by
      rintro rfl
      exact hz (by simpa using h)
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd h₁
    have hk₀ : 0 < k := Nat.pos_of_ne_zero (by intro hzero; simp [hk,hzero] at hn)
    by_cases hv : k • z = 0
    · exact ih k (by rw [hk]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk₀) hk₀ hv
    · have h' : p • (k • z) = 0 := by rw [← mul_smul,← hk,h]
      rcases ((hs.scale k).scale p).dichotomy he with hh | hh
      · exact ⟨p,k,hp,hv,hh⟩
      · exact (hh.2.1 h').elim

def difference (R : H →* AddAut A) (k : H) : A →+ A :=
  (R k).toAddMonoidHom - AddMonoidHom.id A

theorem CentralSystem.difference_active (hc : CentralSystem σ R l u P)
    (hs : Active (fun q => R (l q)) u P x z t) {k : H} (hk : σ k = 1) :
    Active (fun q => R (l q)) u P (R k x - x) (R k z - z) (R k t - t) := by
  apply hs.map (difference R k)
  intro q v
  change (R k * R (l q)) v - R (l q) v = R (l q) (R k v - v)
  rw [map_sub,(hc.kernel.commutes _ _ hk).symm.eq]
  rfl

variable [Countable A] [Countable Λ]

theorem CentralSystem.no_torsion (hc : CentralSystem σ R l u P)
    (hs : Active (fun q => R (l q)) u P x z t) (hp : CentralPrime u P)
    {n : ℕ} (hn : 0 < n) (h : n • z = 0) : x = 0 ∧ z = 0 ∧ t = 0 := by
  rcases hs.dichotomy hc.escape with hh | hh
  · exact hh
  · obtain ⟨p,k,hpr,hk,h₁,h₂,h₃⟩ := hs.prime_multiple hc.escape hh.2.1 hn h
    exact ((hs.scale k) (hp _ _ _ hc p hpr _ _ _ hk h₁ h₂ h₃)).elim

theorem CentralSystem.integral (hc : CentralSystem σ R l u P)
    (hs : Active (fun q => R (l q)) u P x z t) (hp : CentralPrime u P)
    {k : H} (hk : σ k = 1) (hq : embedQ A (R k z) = embedQ A z) :
    R k x = x ∧ R k z = z ∧ R k t = t := by
  obtain ⟨n,hn,he⟩ := embedQ_eq hq
  simpa only [sub_eq_zero] using hc.no_torsion (hc.difference_active hs hk) hp hn he

def RationalPatch (R : H →* AddAut A) (l : D → H) (z : A) : Prop :=
  ∃ m, Adjusts l m ∧ ∀ q r, embedQ A (R (swapError (m q) (m r)) z) = embedQ A z

theorem RationalPatch.integral (h : RationalPatch R l z) (hc : CentralSystem σ R l u P)
    (hs : Active (fun q => R (l q)) u P x z t) (hp : CentralPrime u P) :
    Patch R l x z t := by
  obtain ⟨m,ha,hq⟩ := h
  have hh (q r) := hc.integral hs hp (swapError_kernel σ (m q) (m r)) (hq q r)
  refine ⟨m,ha,?_,?_,?_⟩
  · rintro _ ⟨⟨q,r⟩,rfl⟩
    exact (hh q r).1
  · rintro _ ⟨⟨q,r⟩,rfl⟩
    exact (hh q r).2.1
  · rintro _ ⟨⟨q,r⟩,rfl⟩
    exact (hh q r).2.2

end Pythagorean.Labels
