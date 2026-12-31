import Pythagorean.FaceField

/-!
# Diffuseness on symmetric integer intervals
-/

noncomputable section

namespace Pythagorean.Faces

open Finset PrimeScale Concentration
open scoped Classical

variable {K : Type} [Field K] (η : D →* Kˣ)

def target (b : K) := if hb : b = 0 then (1:Kˣ) else Units.mk0 b hb

def positiveHits (b : K) (n : ℕ) :=
  (Icc 1 n).filter fun i => η (posNat i) = target b

def integerHits (b : K) (n : ℕ) :=
  (Icc (-(n:ℤ)) n).filter fun i => atInteger η i = b

theorem fiber_card {I : Type} (s : Finset I) (E : I → Prop) :
    ∑ x ∈ s, flag (E x) = ((s.filter E).card:ℝ) := by
  simp only [flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem count_absolute (b : K) (n : ℕ) :
    (integerHits η b n).card ≤ 1 + 2 * (positiveHits η b n).card := by
  let s := positiveHits η b n
  let A := s.image (fun i : ℕ => (i:ℤ))
  let B := s.image (fun i : ℕ => -(i:ℤ))
  have h : integerHits η b n ⊆ insert 0 (A ∪ B) := by
    intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    by_cases hz : i = 0
    · exact mem_insert.mpr (.inl hz)
    have hb : b ≠ 0 := by
      rw [← he,atInteger,if_neg hz]
      exact Units.ne_zero _
    have ht : i.natAbs ∈ s := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      rw [atInteger,if_neg hz] at he
      rw [target,dif_neg hb]
      exact Units.ext he
    apply mem_insert_of_mem
    rcases le_total 0 i with hi|hi
    · exact mem_union_left B (mem_image.mpr ⟨i.natAbs,ht,by omega⟩)
    exact mem_union_right A (mem_image.mpr ⟨i.natAbs,ht,by omega⟩)
  have ha : A.card ≤ s.card := card_image_le
  have hb : B.card ≤ s.card := card_image_le
  change _ ≤ 1+2*s.card
  exact (card_le_card h).trans ((card_insert_le _ _).trans
    (by have := card_union_le A B; omega))

theorem relative_card (b : K) (n : ℕ) :
    ((positiveHits η b n).card : ℝ) / n =
      mean n (fun i => flag (η (posNat i) = target b)) := by
  rw [mean,fiber_card,interval,Nat.floor_natCast]
  congr 3
  ext
  simp only [positiveHits,mem_filter]

end Pythagorean.Faces

