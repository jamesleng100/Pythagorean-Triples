import Pythagorean.Action

/-!
# Simultaneous finite tests on parameters
-/

noncomputable section

namespace Pythagorean

open Set

def FiniteTest (E : D → D → Prop) : Prop :=
  ∃ f : D → D, (range f).Finite ∧ ∀ q r, f q = f r → E q r

namespace FiniteTest

variable {E F : D → D → Prop}

theorem of_finite {G : Type} [Finite G] (f : D → G) (h : ∀ q r, f q = f r → E q r) :
    FiniteTest E := by
  let j := Function.invFun f
  refine ⟨j ∘ f,(finite_range j).subset (range_comp_subset_range _ _),?_⟩
  intro q r he
  apply h
  have hh (a) : f (j (f a)) = f a := Function.invFun_eq ⟨a,rfl⟩
  exact (hh _).symm.trans ((congrArg f he).trans (hh _))

theorem trivial (h : ∀ q r, E q r) : FiniteTest E :=
  ⟨fun _ => 1,finite_range_const,fun q r _ => h q r⟩

theorem mono (h : FiniteTest E) (he : ∀ q r, E q r → F q r) : FiniteTest F := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨f,hf,fun q r e => he _ _ (hh q r e)⟩

theorem pair (h : FiniteTest E) (h' : FiniteTest F) :
    FiniteTest (fun q r => E q r ∧ F q r) := by
  obtain ⟨f,hf,hh⟩ := h
  obtain ⟨g,hg,hh'⟩ := h'
  have : Finite (range f) := hf.to_subtype
  have : Finite (range g) := hg.to_subtype
  let j : D → range f × range g := fun q => (⟨_,⟨q,rfl⟩⟩,⟨_,⟨q,rfl⟩⟩)
  apply of_finite j
  intro q r he
  exact ⟨hh q r (congrArg (fun a => a.1.val) he),hh' q r (congrArg (fun a => a.2.val) he)⟩

theorem all {I : Type} (s : Finset I) (A : I → D → D → Prop)
    (h : ∀ i ∈ s, FiniteTest (A i)) : FiniteTest (fun q r => ∀ i ∈ s, A i q r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact trivial (by simp)
  | @insert i s _ ih =>
    have hh := (h i (Finset.mem_insert_self _ _)).pair
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    apply hh.mono
    intro q r he j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact he.1
    · exact he.2 j hj'

theorem select (h : FiniteTest E) : ∃ j : D → D, (range j).Finite ∧ ∀ q, E q (j q) := by
  obtain ⟨f,hf,hh⟩ := h
  refine ⟨Function.invFun f ∘ f,?_,fun q => hh _ _ (Function.invFun_eq ⟨q,rfl⟩).symm⟩
  rw [range_comp]
  exact hf.image _

end FiniteTest

end Pythagorean
