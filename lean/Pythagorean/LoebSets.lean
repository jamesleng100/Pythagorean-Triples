import Pythagorean.LoebScale

/-!
# Internal sets form a ring of sets
-/

noncomputable section

namespace Pythagorean.Cube

open Filter Set MeasureTheory Sieve Concentration
open scoped Topology ENNReal ComplexConjugate

namespace Scale

variable {S : Scale}

abbrev Sets (S : Scale) := (i : ℕ) → Set (S.G i)

def box (S : Scale) (A : S.Sets) : Set S.Point := {x | ∀ᶠ i in S.U, x i ∈ A i}

def basic (S : Scale) := Set.range (@box S)

variable (S) in
theorem box_empty : S.box (fun _ => ∅) = ∅ := by
  ext x
  simp [box,Filter.NeBot.ne (inferInstance : (S.U : Filter ℕ).NeBot)]

variable (S) in
theorem box_univ : S.box (fun _ => univ) = univ := by
  ext x
  simp [box]

theorem box_union (A B : S.Sets) :
    S.box (fun i => A i ∪ B i) = S.box A ∪ S.box B := by
  ext x
  exact Ultrafilter.eventually_or

theorem box_diff (A B : S.Sets) :
    S.box (fun i => A i \ B i) = S.box A \ S.box B := by
  ext x
  simp only [box,mem_setOf_eq,Set.mem_sdiff,eventually_and,Ultrafilter.eventually_not]

theorem box_le {A B : S.Sets} : S.box A ⊆ S.box B ↔ ∀ᶠ i in S.U, A i ⊆ B i := by
  classical
  refine ⟨fun h => ?_,fun he _ hx => (he.and hx).mono (fun _ ht => ht.1 ht.2)⟩
  by_contra hh
  have he := Ultrafilter.eventually_not.mpr hh
  have hg (i : ℕ) : ∃ x : S.G i, ¬A i ⊆ B i → x ∈ A i ∧ x ∉ B i := by
    by_cases hi : A i ⊆ B i
    · exact ⟨0,fun h' => (h' hi).elim⟩
    obtain ⟨x,hx,ht⟩ := Set.not_subset.mp hi
    exact ⟨x,fun _ => ⟨hx,ht⟩⟩
  choose x hx using hg
  have hf := he.mono fun i hi => hx i hi
  have hv : (⟨x⟩ : S.Point) ∈ S.box B := h (show (⟨x⟩ : S.Point) ∈ S.box A from hf.mono fun _ hi => hi.1)
  exact (Ultrafilter.eventually_not.mp (hf.mono fun _ hi => hi.2)) hv

theorem box_eq {A B : S.Sets} : S.box A = S.box B ↔ ∀ᶠ i in S.U, A i = B i := by
  constructor
  · intro h
    filter_upwards [box_le.mp h.subset,box_le.mp h.symm.subset] with _ hx hy
    exact Set.Subset.antisymm hx hy
  intro h
  exact Set.Subset.antisymm (box_le.mpr (h.mono fun _ he => he.subset))
    (box_le.mpr (h.mono fun _ he => he.symm.subset))

theorem ring_sets (S : Scale) : IsSetRing S.basic where
  empty_mem := ⟨_,S.box_empty⟩
  union_mem := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨_,box_union A B⟩
  sdiff_mem := by
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨_,box_diff A B⟩

instance (S : Scale) : MeasurableSpace S.Point := MeasurableSpace.generateFrom S.basic

theorem measurable_box (A : S.Sets) : MeasurableSet (S.box A) :=
  MeasurableSpace.measurableSet_generateFrom ⟨A,rfl⟩

end Scale
end Pythagorean.Cube

