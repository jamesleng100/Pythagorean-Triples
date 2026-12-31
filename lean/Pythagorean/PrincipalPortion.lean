import Pythagorean.PrincipalInputs
import Pythagorean.PrincipalSamples

/-!
# Masses on solutions and on a single interval

The mass on the box keeps the normalization of the triangle problem.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian PrimeScale Concentration Finset
open scoped Classical

variable {X I : Type} {B : ℕ} {δ : ℝ}

theorem Mass.select (μ : Mass X) (hd : 0 < δ) {s : Finset I} (hb : s.card ≤ B)
    (C : I → Set X) (h : δ ≤ μ (⋃ i ∈ s, C i)) :
    ∃ i ∈ s, δ/(B+1) ≤ μ (C i) := by
  by_contra! hsmall
  have he := (h.trans (μ.cover s C)).trans (sum_le_sum fun i hi => (hsmall i hi).le)
  rw [sum_const,nsmul_eq_mul] at he
  have hh : (s.card : ℝ) < B+1 := by exact_mod_cast Nat.lt_succ_of_le hb
  have ht := mul_lt_mul_of_pos_right hh (by positivity : 0 < δ/(B+1))
  rw [mul_div_cancel₀ _ (by positivity : (B:ℝ)+1 ≠ 0)] at ht
  exact ht.not_ge he

def actual (L : Eight → Lattice) (N : ℕ) : Mass (Eight → D) where
  val := portion L N
  empty := by simp [portion,flag]
  nonneg _ := div_nonneg (sum_nonneg fun _ _ => (flag_bounds _).1) (scale_pos _).le
  add A B hd := by
    unfold portion
    rw [← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    by_cases h : inputs L z ∈ A
    · have h' : inputs L z ∉ B := Set.disjoint_left.mp hd h
      simp [flag,h,h']
    simp [flag,h]

theorem actual_val (L : Eight → Lattice) (N : ℕ) (E : Set (Eight → D)) :
    actual L N E = portion L N E := rfl

abbrev Interval (N : ℕ) := ↥(interval (↑(2*N : ℕ)))

theorem interval_has {N : ℕ} (hn : 0 < N) : Nonempty (Interval N) :=
  ⟨⟨1,by simp only [interval,Finset.mem_Icc,Nat.floor_natCast]; omega⟩⟩

theorem interval_avg (N : ℕ) (f : ℕ → ℝ) :
    avg (fun n : Interval N => f n.val) = mean (↑(2*N : ℕ)) f := by
  rw [avg,Finset.sum_coe_sort _ f,Fintype.card_coe,mean]
  simp only [interval,Nat.card_Icc,Nat.floor_natCast,Nat.add_sub_cancel]

theorem weight_interval (N : ℕ) (H : Subgroup D) (q : D) :
    empirical (fun n : Interval N => posNat n.val) {a | Same H a q} = weight N H q :=
  interval_avg N (fun n => flag (Same H (posNat n) q))

end Pythagorean.Principal

