import Mathlib

/-!
# A finite product calculation for disjoint recovery pairs

Normalization is unnecessary. All equalities are relative to the total
weight. A coordinate flip proves the key factorization directly.
-/

noncomputable section

namespace Pythagorean.Recovery

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℝ}

abbrev Sample (I : Type) := I → Bool

def bit (ω : Sample I) (i : I) : ℝ := if ω i then 1 else 0

def cost (t : ℝ) (b : Bool) : ℝ := if b then t else 1-t

def mass (t : ℝ) (ω : Sample I) : ℝ := ∏ i, cost t (ω i)

def mean (t : ℝ) (f : Sample I → ℝ) : ℝ := ∑ ω, mass t ω * f ω

omit [DecidableEq I] in
theorem mass_pos (ht : 0 < t) (ht' : t < 1) (ω : Sample I) : 0 < mass t ω := by
  apply Finset.prod_pos
  intro i _
  unfold cost
  split
  · exact ht
  · exact sub_pos.mpr ht'

def flip (i : I) (ω : Sample I) : Sample I := fun j => if j = i then !(ω j) else ω j

omit [Fintype I] in
theorem flip_involutive (i : I) : Function.Involutive (flip i) := by
  intro ω
  funext j
  by_cases h : j = i <;> simp [flip,h]

omit [Fintype I] in
theorem bit_flip_ne {i j : I} (h : j ≠ i) (ω : Sample I) :
    bit (flip i ω) j = bit ω j := by simp [flip,bit,h]

theorem mass_flip (i : I) (t : ℝ) (ω : Sample I) :
    mass t (flip i ω) * (bit (flip i ω) i - t) = -(mass t ω * (bit ω i - t)) := by
  have hh : ∏ j ∈ univ.erase i, cost t (flip i ω j) =
      ∏ j ∈ univ.erase i, cost t (ω j) := by
    apply prod_congr rfl
    intro j hj
    rw [flip,if_neg (mem_erase.mp hj).1]
  unfold mass
  rw [← mul_prod_erase univ (fun j => cost t (flip i ω j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => cost t (ω j)) (mem_univ i),hh]
  cases h : ω i <;> simp [cost,bit,flip,h] <;> ring

theorem mean_bit (i : I) (t : ℝ) (f : Sample I → ℝ)
    (h : ∀ ω, f (flip i ω) = f ω) :
    mean t (fun ω => bit ω i * f ω) = t * mean t f := by
  let g := fun ω => (mass t ω * (bit ω i - t)) * f ω
  have he : (∑ ω, g ω) = - ∑ ω, g ω := by
    calc
      _ = ∑ ω, g (flip i ω) := (Equiv.sum_comp (flip_involutive i).toPerm g).symm
      _ = ∑ ω, -g ω := by
        apply sum_congr rfl
        intro ω _
        unfold g
        rw [mass_flip,h,neg_mul]
      _ = _ := sum_neg_distrib g
  have hz : (∑ ω, g ω) = 0 := by linarith
  apply sub_eq_zero.mp
  unfold mean
  rw [Finset.mul_sum,← sum_sub_distrib,← hz]
  apply sum_congr rfl
  intro ω _
  unfold g
  ring

theorem mean_bit_alone (i : I) (t : ℝ) :
    mean t (fun ω => bit ω i) = t * mean t (fun _ : Sample I => 1) := by
  simpa only [mul_one] using mean_bit i t (fun _ => 1) (fun _ => rfl)

theorem mean_sum {J : Type} (s : Finset J) (t : ℝ) (f : J → Sample I → ℝ) :
    mean t (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, mean t (f i) := by
  unfold mean
  simp only [Finset.mul_sum]
  exact sum_comm

end Pythagorean.Recovery
