import Pythagorean.FieldRecipes

/-!
# Transferring an algebraic determination to other samples

A single finite list and a single event work for all subsequent
substitutions, including substitutions of parameters that depend
on the size of the box.
-/

noncomputable section

namespace Pythagorean.Faces

open Filter Set

variable {X K Y : Type} [Field K] {P : Ultrafilter X}
  {S : Set (X → K)} {E : Set X} {f : X → K}

def Determination (E : Set X) (S : Set (X → K)) (f : X → K) :=
  ∀ {Y : Type} (Q : Ultrafilter Y) (π : Y → X), (∀ᶠ y in (Q : Filter Y), π y ∈ E) →
    ∀ H : Subfield (Values Q K),
      (∀ t ∈ S, sampleMap Q (t ∘ π) ∈ H) → IsAlgebraic H (sampleMap Q (f ∘ π))

theorem uniform_formula {c : ℕ → X → K} (h : ∀ i, Formula S (c i)) (n : ℕ) :
    ∃ T : Set (X → K), T.Finite ∧ T ⊆ S ∧ ∀ i < n, Formula T (c i) := by
  unfold Formula at h
  choose s hs he ht using h
  refine ⟨_,(finite_Iio n).biUnion (fun i _ => hs i),?_,?_⟩
  · exact iUnion₂_subset fun i _ => he i
  intro i hi
  exact ⟨s i,hs i,subset_iUnion₂_of_subset i hi Subset.rfl,ht i⟩

theorem zero_at_sample {f : X → K} :
    sampleMap P f = 0 ↔ ∀ᶠ x in (P : Filter X), f x = 0 :=
  Germ.coe_eq (g := (0 : X → K))

theorem finite_determination (h : IsAlgebraic (Generated P S) (sampleMap P f)) :
    ∃ E ∈ P, ∃ T : Set (X → K), T.Finite ∧ T ⊆ S ∧ Determination E T f := by
  obtain ⟨n,i,a,hi,hv,ha,he⟩ := (algebraic_iff_witness _ _).mp h
  choose c hc hc' using fun j => formula_of_mem (ha j)
  obtain ⟨T,hT,hs,ht⟩ := uniform_formula hc' n
  let F := ∑ j ∈ Finset.range n, c j * f^j
  have hf : sampleMap P F = 0 := by
    simp only [F,map_sum,map_mul,map_pow,hc]
    exact he
  have hn : ∀ᶠ x in (P : Filter X), c i x ≠ 0 :=
    Ultrafilter.compl_mem_iff_notMem.mpr fun hh =>
      hv ((hc i).symm.trans (zero_at_sample.mpr hh))
  let A := {x | c i x ≠ 0 ∧ F x = 0}
  have hA : A ∈ P := hn.and (zero_at_sample.mp hf)
  refine ⟨A,hA,T,hT,hs,?_⟩
  intro Y Q π hπ H hH
  let b := fun j => if j < n then sampleMap Q (c j ∘ π) else 0
  apply (algebraic_iff_witness _ _).mpr
  refine ⟨n,i,b,hi,?_,?_,?_⟩
  · rw [show b i = sampleMap Q (c i ∘ π) from if_pos hi,ne_eq,zero_at_sample]
    intro hz
    obtain ⟨y,hy,hy'⟩ := (hπ.and hz).exists
    exact hy.1 hy'
  · intro j
    unfold b
    split
    · next hj => exact realize_formula (ht j hj) Q π H hH
    exact H.zero_mem
  have hu : sampleMap Q (F ∘ π) = 0 :=
    zero_at_sample.mpr (hπ.mono fun _ h' => h'.2)
  refine Eq.trans ?_ hu
  have hw : F ∘ π = ∑ j ∈ Finset.range n, (c j ∘ π) * (f ∘ π)^j := by
    funext y
    simp only [F,Function.comp_apply,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply]
  rw [hw,map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul,map_pow,show b j = sampleMap Q (c j ∘ π) from if_pos (Finset.mem_range.mp hj)]

theorem Determination.apply (h : Determination E S f) (Q : Ultrafilter Y)
    (π : Y → X) (hE : ∀ᶠ y in (Q : Filter Y), π y ∈ E) :
    IsAlgebraic (Generated Q ((fun t => t ∘ π) '' S)) (sampleMap Q (f ∘ π)) :=
  h Q π hE _ fun t ht => Subfield.subset_closure ⟨_,⟨t,ht,rfl⟩,rfl⟩

end Pythagorean.Faces

