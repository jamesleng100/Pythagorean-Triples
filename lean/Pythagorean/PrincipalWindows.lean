import Pythagorean.PrincipalCuts
import Pythagorean.PrincipalSamples

/-!
# A bounded family of small residue classes covering almost all the region

The cells need not be disjoint. An empty cell carries zero empirical
mass and may be assigned an arbitrary comparison probability.
-/

noncomputable section

namespace Pythagorean.Principal

open Gaussian Concentration Finset
open scoped Classical

variable {I X : Type} [Fintype I]

theorem window_cover (s : Finset X) (t : I → Finset X) (E : X → Prop) :
    ∑ x ∈ s, flag (E x) ≤ (∑ x ∈ s, flag (¬∃ i, x ∈ t i)) +
      ∑ i, ∑ x ∈ t i, flag (E x) := by
  have h (x : X) : flag (E x) ≤ flag (¬∃ i, x ∈ t i) +
      ∑ i, flag (x ∈ t i ∧ E x) := by
    by_cases hx : ∃ i, x ∈ t i
    · obtain ⟨i,hi⟩ := hx
      refine le_add_of_nonneg_of_le (flag_bounds _).1 ?_
      have hh := single_le_sum (f := fun j => flag (x ∈ t j ∧ E x))
        (fun _ _ => (flag_bounds _).1) (mem_univ i)
      simpa only [hi,true_and] using hh
    exact le_add_of_le_of_nonneg ((flag_bounds _).2.trans_eq (by rw [flag,if_pos hx]))
      (sum_nonneg fun _ _ => (flag_bounds _).1)
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  rw [sum_add_distrib,sum_comm (s := s) (t := univ)]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  have he (x : X) : flag (x ∈ t i ∧ E x) = if x ∈ t i then flag (E x) else 0 := by
    by_cases hx : x ∈ t i <;> simp [hx,flag]
  simp_rw [he]
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2)
    (fun _ _ _ => (flag_bounds _).1)

def rate (s : Finset X) (E : X → Prop) := avg fun x : s => flag (E x.val)

theorem rate_nonneg (s : Finset X) (E : X → Prop) : 0 ≤ rate s E :=
  avg_nonneg fun _ => (flag_bounds _).1

theorem rate_le (s : Finset X) (E : X → Prop) : rate s E ≤ 1 := by
  by_cases h : s.Nonempty
  · haveI : Nonempty ↥s := ⟨⟨h.choose,h.choose_spec⟩⟩
    exact avg_le fun _ => (flag_bounds _).2
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [rate,avg]

theorem rate_count (s : Finset X) (E : X → Prop) :
    (∑ x ∈ s, flag (E x)) = s.card * rate s E := by
  rw [rate,avg,Finset.sum_coe_sort _ (fun x => flag (E x)),Fintype.card_coe]
  by_cases h : s.Nonempty
  · exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_pos.mpr h).ne')).symm
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

end Pythagorean.Principal

