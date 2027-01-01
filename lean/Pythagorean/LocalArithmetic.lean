import Pythagorean.LocalExceptions
import Pythagorean.LocalSplit
import Pythagorean.CubeUniform

/-!
# Isolating finitely many exceptional primes from a varying homomorphism
-/

noncomputable section

namespace Pythagorean.Residues

open Finset Filter Sieve Concentration Pythagorean.Cube
open scoped Classical

variable {p a b n X H K : ℕ} {B : Set ℕ} {s : Finset ℕ}
    {G : Type} [CommGroup G] {U V : D →* G}

theorem mem_primes : p ∈ primes a ↔ p.Prime ∧ p ≤ a := by
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

theorem mem_tail : p ∈ tailPrimes B a b ↔ p.Prime ∧ p ≤ b ∧ p ∈ B ∧ a < p := by
  rw [tailPrimes,mem_filter,mem_primes,and_assoc]

theorem outside_excluded (hn : 0 < n) (hx : n ≤ X) (he : n ∉ excluded X H s) :
    ∀ p ∈ s, ¬ p^H ∣ n :=
  fun p hp hd => he (mem_biUnion.mpr ⟨p,hp,multiple_mem hn hx hd⟩)

def Agrees (U V : D →* G) (B : Set ℕ) (a : ℕ) :=
  ∀ p : ℕ, p.Prime → V (posNat p) = if p ≤ a ∨ p ∈ B then 1 else U (posNat p)

theorem factored (h : Agrees U V B a) (hn : 0 < n) (hx : n ≤ X)
    (hl : n ∉ excluded X H (primes a)) (hm : n ∉ excluded X K (tailPrimes B a b))
    (ht : n ∉ excluded X 1 (tailPrimes B b X)) :
    U (posNat n) = table U (primes a) H n *
      (table U (tailPrimes B a b) K n * V (posNat n)) := by
  rw [table_eq U (fun _ hp => (mem_primes.mp hp).1) hn (outside_excluded hn hx hl),
    table_eq U (fun _ hp => (mem_tail.mp hp).1) hn (outside_excluded hn hx hm),
    mul_comm (piece U (primes a) _),← div_eq_iff_eq_mul]
  refine piece_split U V hn ?_
  intro p hp hd
  by_cases hpa : p ≤ a
  · simp [mem_primes,mem_tail,h p hp,hp,hpa,not_lt.mpr hpa]
  have hap := lt_of_not_ge hpa
  by_cases hB : p ∈ B
  · have hb : p ≤ b := by
      by_contra! he
      have hmem : p ∈ tailPrimes B b X :=
        mem_tail.mpr ⟨hp,(Nat.le_of_dvd hn hd).trans hx,hB,he⟩
      exact outside_excluded hn hx ht p hmem (by simpa only [pow_one] using hd)
    simp [mem_primes,mem_tail,h p hp,hp,hpa,hap,hB,hb]
  simp [mem_primes,mem_tail,h p hp,hp,hpa,hB]

theorem split_moving {ι : Type} {P : Ultrafilter ι} {A : ι → Type} [∀ i, CommGroup (A i)]
    (U : ∀ i, D →* A i) (a : ℕ) (B : Set ℕ)
    (hu : ∀ p : ℕ, p.Prime → p ∉ B → ∀ᶠ i in (P : Filter ι), U i (posNat p) = 1) :
    ∃ V : ∀ i, D →* A i, Moving P V ∧ ∀ i, Agrees (U i) (V i) B a := by
  choose V hv using fun i => prime_hom
    (fun p => if p ≤ a ∨ p ∈ B then 1 else U i (posNat p))
  refine ⟨V,?_,hv⟩
  intro p hp
  by_cases he : p ≤ a ∨ p ∈ B
  · exact Eventually.of_forall fun i => (hv i p hp).trans (if_pos he)
  filter_upwards [hu p hp (fun h => he (Or.inr h))] with i hi
  rw [hv i p hp,if_neg he,hi]

end Pythagorean.Residues

