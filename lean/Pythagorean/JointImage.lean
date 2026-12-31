import Pythagorean.ProjectionBound

/-!
# Passing from each finite list to an unrestricted product of groups

The exceptional sets for the individual coordinates may differ. Only
a finite union is removed at any stage.
-/

noncomputable section

namespace Pythagorean.Bohr

open Labels Set

variable {J ι : Type} {G : J → Type} [∀ j, CommGroup (G j)]
  {u : ι → Weights} {P : Ultrafilter ι} {E : Set Param} {f : D → ∀ j, G j}

omit [∀ j, CommGroup (G j)] in
theorem finite_range_of_coordinates [Finite J]
    (h : ∀ j, (range fun q => f q j).Finite) : (range f).Finite := by
  let A (j) := range fun q => f q j
  have : ∀ j, Finite ↥(A j) := fun j => (h j).to_subtype
  let k := fun x : (∀ j, A j) => fun j => (x j).val
  apply (finite_range k).subset
  rintro _ ⟨q,rfl⟩
  exact ⟨fun j => ⟨f q j,⟨q,rfl⟩⟩,rfl⟩

theorem joint_image (hf : FiniteDefect f) (ht : RotationTest u P) (he : ¬ Rare u P E)
    (h : ∀ j, (range fun q => f q j).Finite ∧
      ∃ A, Rare u P A ∧ Determines (fun q => f q j) (E \ A)) :
    (range f).Finite := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hh => exact finite_range_of_coordinates (fun j => (h j).1)
  | inr hh =>
    refine finite_of_projections hf ht he ?_
    intro n q hi
    let K := Fin n × Fin n
    have hx (i : K) : ∃ j, i.1 ≠ i.2 → f (q i.1) j ≠ f (q i.2) j := by
      by_cases hd : i.1 = i.2
      · exact ⟨Classical.choice hh,fun hn => (hn hd).elim⟩
      have hn : f (q i.1) ≠ f (q i.2) := hi.ne hd
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
      exact ⟨j,fun _ => hj⟩
    choose c hc using hx
    choose A ha hd using fun i : K => (h (c i)).2
    let π : (∀ j, G j) →* (∀ i, G (c i)) := {
      toFun x i := x (c i)
      map_one' := rfl
      map_mul' _ _ := rfl
    }
    let B := ⋃ i ∈ (Finset.univ : Finset K), A i
    refine ⟨_,_,π,B,finite_range_of_coordinates (fun i => (h (c i)).1),?_,
      Rare.finiteUnion (fun i _ => ha i),?_⟩
    · intro i j hij
      exact Classical.byContradiction fun hn => hc (i,j) hn (congrFun hij (i,j))
    · intro p hp r hr hpr
      have hs {x} (hx : x ∈ E \ B) (i) : x ∈ E \ A i :=
        ⟨hx.1,fun h' => hx.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,h'⟩)⟩
      funext i
      exact hd i p (hs hp i) r (hs hr i) (congrFun hpr i)

end Pythagorean.Bohr

