import Pythagorean.ProjectionAlgebra

/-!
# Short fraction representations

Represent the numerator and denominator by linear combinations
of auxiliary values. Minimize the joint support of the two sums.
-/

noncomputable section

namespace Pythagorean.Faces

open Finset

variable {E J : Type} [Field E] {A H : Subfield E} {x : E}

theorem finite_algebra_sum (hx : x ∈ Algebra.adjoin A (H : Set E)) :
    ∃ (n : ℕ) (c u : Fin n → E), (∀ i, c i ∈ A) ∧ (∀ i, u i ∈ H) ∧
      ∑ i, c i * u i = x := by
  have he : x ∈ Submodule.span A (H : Set E) := by
    change x ∈ (Algebra.adjoin A (H : Set E)).toSubmodule at hx
    rw [Algebra.adjoin_eq_span_of_subset] at hx
    · exact hx
    have hh : Submonoid.closure (H : Set E) ≤ H.toSubmonoid :=
      Submonoid.closure_le.mpr (fun _ h => h)
    exact fun _ h => Submodule.subset_span (hh h)
  obtain ⟨n,f,g,hg⟩ := Submodule.mem_span_set'.mp he
  refine ⟨n,fun i => f i,fun i => g i,fun i => (f i).property,fun i => (g i).property,?_⟩
  simp only [Algebra.smul_def] at hg
  exact hg

def lin (s : Finset J) (c v : J → E) := ∑ i ∈ s, c i * v i

def RepresentsFraction (A : Subfield E) (x : E) (u v : J → E)
    (s : Finset J) (c : J → E) :=
  (∀ i, c i ∈ A) ∧ lin s c v ≠ 0 ∧ lin s c (fun i => u i - x * v i) = 0

structure Short (A H : Subfield E) (x : E) where
  J : Type
  s : Finset J
  u : J → E
  v : J → E
  c : J → E
  hu : ∀ i, u i ∈ H
  hv : ∀ i, v i ∈ H
  fraction : RepresentsFraction A x u v s c
  shortest : ∀ t d, RepresentsFraction A x u v t d → s.card ≤ t.card

theorem shortest_fraction (hx : x ∈ hull A (H : Set E)) : Nonempty (Short A H x) := by
  classical
  obtain ⟨d,hd,hn,hg⟩ := denominator hx
  obtain ⟨n,f,a,hf,ha,he⟩ := finite_algebra_sum hg
  obtain ⟨m,g,b,hg,hb,he'⟩ := finite_algebra_sum hd
  let u : (Fin n ⊕ Fin m) → E := Sum.elim a 0
  let v : (Fin n ⊕ Fin m) → E := Sum.elim 0 b
  let c := Sum.elim f g
  have hc : RepresentsFraction A x u v univ c := by
    refine ⟨?_,?_,?_⟩
    · rintro (i|i)
      · exact hf i
      exact hg i
    · rw [lin,Fintype.sum_sum_type]
      simpa [c,v,he'] using hn
    rw [lin,Fintype.sum_sum_type]
    simp only [c,u,v,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      mul_zero,sub_zero,zero_sub,mul_neg,sum_neg_distrib,he]
    simp only [show ∀ i, g i * (x * b i) = x * (g i * b i) from fun i => mul_left_comm _ _ _]
    rw [← mul_sum,he']
    ring
  have he : ∃ k : ℕ, ∃ s : Finset (Fin n ⊕ Fin m), ∃ c, RepresentsFraction A x u v s c ∧ s.card = k :=
    ⟨_,_,_,hc,rfl⟩
  obtain ⟨s,c',hs,hh⟩ := Nat.find_spec he
  refine ⟨⟨_,s,u,v,c',?_,?_,hs,fun t e ht => hh.le.trans (Nat.find_min' he ⟨t,e,ht,rfl⟩)⟩⟩
  · rintro (i|i)
    · exact ha i
    exact H.zero_mem
  rintro (i|i)
  · exact H.zero_mem
  exact hb i

end Pythagorean.Faces

