import Pythagorean.ProfilePredict
import Pythagorean.SparseUnion

/-!
# A single congruence for all predictable restrictions
-/

noncomputable section

namespace Pythagorean.Profiles

open Filter Finset Sieve Concentration Spectrum Signal
open scoped Classical

variable {F : Type} [CommGroup F] {A : D →* F} {ξ : F →* Circle}
    {q m n : ℕ} {B T : Set ℕ}

def Clean (B : Set ℕ) (n : ℕ) := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∉ B

theorem Clean.coprime (hn : Clean B n) (hq : 0 < q) (hb : ∀ p ≤ q, p ∈ B) :
    n.Coprime q := by
  by_contra h
  obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hn.2 p hp hd (hb p (Nat.le_of_dvd hq he))

theorem Clean.mul (hm : Clean B m) (hn : Clean B n) : Clean B (m*n) := by
  refine ⟨mul_pos hm.1 hn.1,fun p hp h => ?_⟩
  exact (hp.dvd_mul.mp h).elim (hm.2 p hp) (hn.2 p hp)

theorem clean_one (B : Set ℕ) : Clean B 1 :=
  ⟨Nat.zero_lt_one,fun _ hp hd => (hp.not_dvd_one hd).elim⟩

theorem Clean.prod {I : Type} {s : Finset I} {a : I → ℕ} (h : ∀ i ∈ s, Clean B (a i)) :
    Clean B (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact clean_one _
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Matches.agree (h : Matches A ξ q T) (hs : T ⊆ B) (hq : 0 < q)
    (hb : ∀ p ≤ q, p ∈ B)
    (hm : Clean B m) (hn : Clean B n) (he : m ≡ n [MOD q]) :
    ξ (A (posNat m)) = ξ (A (posNat n)) := by
  obtain ⟨j,χ,hj,hχ⟩ := h
  have hv {a} (ha : Clean B a) : ξ (A (posNat a)) = χ (j (posNat a)) := by
    have ht := from_prime_values ((ξ.comp A)/(χ.comp j)) ha.1 (by
      intro p hp hd
      rw [MonoidHom.div_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,div_eq_one]
      exact hχ p hp fun h => ha.2 p hp hd (hs h))
    exact div_eq_one.mp ht
  have hx : j (posNat m) = j (posNat n) := by
    apply Units.ext
    rw [hj _ hm.1 (hm.coprime hq hb),hj _ hn.1 (hn.coprime hq hb)]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  rw [hv hm,hv hn,hx]

def Agreement (A : D →* F) (q : ℕ) (B : Set ℕ) :=
  ∀ ξ : F →* Circle, Predictable A ξ → ∀ m n, Clean B m → Clean B n →
    m ≡ n [MOD q] → ξ (A (posNat m)) = ξ (A (posNat n))

theorem common_agreement [Finite F] (A : D →* F) :
    ∃ (q : ℕ) (T : Set ℕ), 0 < q ∧ Sparse T ∧ ∀ B : Set ℕ,
      T ⊆ B → (∀ p ≤ q, p ∈ B) → Agreement A q B := by
  letI := Fintype.ofFinite F
  have : Finite (F →* Circle) := finite_dual _
  letI := Fintype.ofFinite (F →* Circle)
  have ex (ξ : F →* Circle) : ∃ (q : ℕ) (T : Set ℕ),
      0 < q ∧ Sparse T ∧ (Predictable A ξ → Matches A ξ q T) := by
    by_cases h : Predictable A ξ
    · obtain ⟨q,T,hq,ht,hm⟩ := h
      exact ⟨q,T,hq,ht,fun _ => hm⟩
    exact ⟨1,∅,Nat.zero_lt_one,sparse_empty,fun h' => (h h').elim⟩
  choose d E hd hs he using ex
  let q := ∏ ξ, d ξ
  have hq : 0 < q := prod_pos fun ξ _ => hd ξ
  refine ⟨q,⋃ ξ ∈ univ, E ξ,hq,Sparse.biUnion (fun ξ _ => hs ξ),?_⟩
  intro B hB hb ξ hξ m n hm hn h
  have hv : d ξ ∣ q := dvd_prod_of_mem _ (mem_univ ξ)
  refine (he ξ hξ).agree (fun p hp => hB (Set.mem_iUnion₂.mpr ⟨ξ,mem_univ _,hp⟩))
    (hd ξ) (fun p hp => hb p (hp.trans (Nat.le_of_dvd hq hv))) hm hn (h.of_dvd hv)

end Pythagorean.Profiles

