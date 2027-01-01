import Pythagorean.LocalPeriod
import Pythagorean.SparsePrimes

/-!
# A uniform exceptional set for truncated factorizations on a finite interval
-/

noncomputable section

namespace Pythagorean.Residues

open Finset Filter Concentration Sieve
open scoped Classical Topology

variable {n p a d H X : ℕ} {s : Finset ℕ} {τ : ℝ} {B : Set ℕ}

def multiples (X d : ℕ) := (Icc 1 (X/d)).image (d * ·)

theorem multiple_mem (hn : 0 < n) (hx : n ≤ X) (hd : d ∣ n) :
    n ∈ multiples X d := by
  obtain ⟨j,rfl⟩ := hd
  have hp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  have hj : 0 < j := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hp).mpr
    (by rwa [mul_comm])⟩,rfl⟩

def excluded (X H : ℕ) (s : Finset ℕ) := s.biUnion fun p => multiples X (p^H)

theorem excluded_bound (X H : ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    ((excluded X H s).card:ℝ) ≤ (∑ p ∈ s, 1/(p:ℝ)^H)*X := by
  rw [sum_mul]
  have hh : (excluded X H s).card ≤ ∑ p ∈ s, (multiples X (p^H)).card := card_biUnion_le
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_sum]
  refine sum_le_sum fun p hp => ?_
  have hu : 0 < (p:ℝ)^H := by have := (hs p hp).pos; positivity
  have hm : (multiples X (p^H)).card ≤ (Icc 1 (X/p^H)).card := card_image_le
  refine (Nat.cast_le.mpr hm).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel,div_mul_eq_mul_div,one_mul,le_div_iff₀ hu]
  exact_mod_cast Nat.div_mul_le_self X (p^H)

theorem deep_cutoff (hs : ∀ p ∈ s, Nat.Prime p) (ht : 0 < τ) :
    ∃ H : ℕ, 0 < H ∧ (∑ p ∈ s, 1/(p:ℝ)^H) < τ := by
  have hh (p : ℕ) (hp : p ∈ s) :
      Tendsto (fun H : ℕ => 1/(p:ℝ)^H) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
      (by exact_mod_cast (hs p hp).one_lt : (1:ℝ) < p))
  have he := tendsto_finsetSum s hh
  rw [sum_const_zero] at he
  exact ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds ht))).exists

def tailPrimes (B : Set ℕ) (a X : ℕ) :=
  (primes X).filter (fun p => p ∈ B ∧ a < p)

theorem tail_spec (hp : p ∈ tailPrimes B a X) : Nat.Prime p ∧ p ∈ B ∧ a < p :=
  ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩

theorem exception_tail (hB : Sparse B) (ht : 0 < τ) :
    ∃ Y : ℕ, ∀ a ≥ Y, ∀ X : ℕ, ((excluded X 1 (tailPrimes B a X)).card:ℝ) ≤ τ*X := by
  obtain ⟨Y,hY⟩ := hB τ ht
  refine ⟨Y,fun a ha X => ?_⟩
  refine (excluded_bound X 1 (fun p hp => (tail_spec hp).1)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  simp only [pow_one]
  refine (hY _ ?_).le
  intro p hp
  exact ⟨(tail_spec hp).1,(tail_spec hp).2.1,ha.trans_lt (tail_spec hp).2.2⟩

end Pythagorean.Residues

