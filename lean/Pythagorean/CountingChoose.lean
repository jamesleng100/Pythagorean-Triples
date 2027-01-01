import Pythagorean.CountingLift
import Pythagorean.CodeBorel

/-!
# A measurable first witness in a countable list

The fallback value is used only off the event of existence.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set
open scoped ENNReal

variable {X Y I J : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace I] [MeasurableSpace J] [StandardBorelSpace I] [StandardBorelSpace J]

namespace Enumeration

open Classical

def firstHit (p : ℕ → Prop) := if h : ∃ n, p n then Nat.find h else 0

theorem firstHit_spec {p : ℕ → Prop} (h : ∃ n, p n) : p (firstHit p) := by
  rw [firstHit,dif_pos h]
  exact Nat.find_spec h

theorem firstHit_meas {p : X → ℕ → Prop} (hp : ∀ n, MeasurableSet {x | p x n}) :
    Measurable (fun x => firstHit (p x)) := by
  apply measurable_to_countable'
  intro n
  have he : (fun x => firstHit (p x)) ⁻¹' {n} =
      {x | p x n ∧ ∀ m, m < n → ¬ p x m} ∪ {x | ¬ (∃ m, p x m) ∧ 0 = n} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_setOf_eq]
    by_cases h : ∃ m, p x m
    · rw [firstHit,dif_pos h]
      constructor
      · rintro rfl
        exact Or.inl ⟨Nat.find_spec h,fun _ hm => Nat.find_min h hm⟩
      rintro (⟨hn,ht⟩|⟨hx,_⟩)
      · exact le_antisymm (Nat.find_min' h hn) (le_of_not_gt fun hl => ht _ hl (Nat.find_spec h))
      exact (hx h).elim
    rw [firstHit,dif_neg h]
    simp only [show ¬ p x n from fun he => h ⟨n,he⟩,false_and,false_or,h,not_false_eq_true,true_and]
  rw [he]
  exact ((hp n).inter (Codes.all_meas fun m =>
    Codes.imp_meas (MeasurableSet.const (m < n)) (hp m).compl)).union
      ((Codes.some_meas hp).compl.inter (MeasurableSet.const _))

def select (r : ℕ → I) (p : ℕ → Prop) := r (firstHit p)

theorem select_spec {r : ℕ → I} {p : ℕ → Prop} (h : ∃ n, p n) :
    ∃ n, p n ∧ r n = select r p := ⟨_,firstHit_spec h,rfl⟩

theorem select_meas {r : ℕ → X → I} {p : X → ℕ → Prop}
    (hr : ∀ n, Measurable (r n)) (hp : ∀ n, MeasurableSet {x | p x n}) :
    Measurable (fun x => select (fun n => r n x) (p x)) := by
  have hh : Measurable (fun v : X × ℕ => r v.2 v.1) :=
    measurable_from_prod_countable_left hr
  exact hh.comp (measurable_id.prodMk (firstHit_meas hp))

end Enumeration
end Pythagorean

