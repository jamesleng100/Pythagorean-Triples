import Pythagorean.FiniteFamily
import Pythagorean.Orders

/-!
# Measurable enumerations of a finite set with a distinguished label
-/

noncomputable section

namespace Pythagorean.Labels

open MeasureTheory Set Filter
open Pythagorean.Ordering

variable {E : Type} {s : ℕ}

def Enumerates (A : Finset E) (e : Fin s → E) : Prop :=
  Function.Injective e ∧ ∀ z, z ∈ A ↔ ∃ i, e i = z

theorem exists_enumeration (A : Finset E) (v : E) (j : Fin s) :
    ∃ e : Fin s → E, e j = v ∧ (v ∈ A → A.card = s → Enumerates A e) := by
  classical
  by_cases h : v ∈ A ∧ A.card = s
  · let d : Fin s ≃ ↥A := (Fintype.equivFinOfCardEq
      (show Fintype.card ↥A = s by rw [Fintype.card_coe,h.2])).symm
    let f := (Equiv.swap j (d.symm ⟨v,h.1⟩)).trans d
    refine ⟨fun i => (f i).val,?_,fun _ _ => ⟨?_,?_⟩⟩
    · simp [f]
    · intro i k hik
      exact f.injective (Subtype.ext hik)
    · intro z
      constructor
      · intro hz
        exact ⟨f.symm ⟨z,hz⟩,by simp⟩
      · rintro ⟨i,rfl⟩
        exact (f i).property
  · exact ⟨fun _ => v,rfl,fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)⟩

def enumerate (v : E) (j : Fin s) (A : Finset E) :=
  Classical.choose (exists_enumeration A v j)

theorem enumerate_at (v : E) (j : Fin s) (A : Finset E) : enumerate v j A j = v :=
  (Classical.choose_spec (exists_enumeration A v j)).1

theorem enumerates (j : Fin s) {A : Finset E} {v : E} (hv : v ∈ A) (hc : A.card = s) :
    Enumerates A (enumerate v j A) :=
  (Classical.choose_spec (exists_enumeration A v j)).2 hv hc

def matchPerm (e f : Fin s → E) : Equiv.Perm (Fin s) := by
  classical
  exact if h : ∃ a : Equiv.Perm (Fin s), ∀ i, f (a i) = e i then h.choose else 1

theorem matchPerm_spec {e f : Fin s → E} (hi : Function.Injective e)
    (h : ∀ i, ∃ j, f j = e i) (i : Fin s) : f (matchPerm e f i) = e i := by
  classical
  choose a ha using h
  have hin : Function.Injective a := by
    intro j k hjk
    apply hi
    rw [← ha,← ha,hjk]
  have hex : ∃ b : Equiv.Perm (Fin s), ∀ j, f (b j) = e j :=
    ⟨Equiv.ofBijective a ⟨hin,Finite.surjective_of_injective hin⟩,ha⟩
  rw [matchPerm,dif_pos hex]
  exact hex.choose_spec i

variable {Y : Type} [MeasurableSpace Y] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

theorem measurable_matchPerm {e f : Y → Fin s → E} (he : Measurable e)
    (hf : Measurable f) : Measurable (fun y => matchPerm (e y) (f y)) :=
  (measurable_of_countable (fun p : (Fin s → E) × (Fin s → E) =>
    matchPerm p.1 p.2)).comp (he.prodMk hf)

end Pythagorean.Labels
