import Pythagorean.DetectFraction

/-!
# A finite subset of the first field controlling membership in a compositum
-/

noncomputable section

namespace Pythagorean.Faces

open Finset Set

variable {E k : Type} [Field E] [Field k] [Algebra k E]
    {A P : Subfield E} {H : IntermediateField k E} {x : E}

namespace Short

variable {M : Subfield E} (R : Short A M x)

theorem recover {j : R.J} (hj : j ∈ R.s) (h : ∀ i ∈ R.s, R.c i / R.c j ∈ P) :
    x ∈ hull P (M : Set E) := by
  let B := hull P (M : Set E)
  have hm (u : R.J → E) (hu : ∀ i, u i ∈ M) :
      lin R.s R.c u / R.c j ∈ B := by
    rw [lin,Finset.sum_div]
    apply B.sum_mem
    intro i hi
    rw [mul_div_right_comm]
    exact B.mul_mem (base_le_hull (h i hi)) (subset_hull (hu i))
  have hn := R.nondegenerate R.fraction hj
  have he : lin R.s R.c R.u = x * lin R.s R.c R.v := by
    have ht := R.fraction.2.2
    simp only [lin,mul_sub,sum_sub_distrib,
      show ∀ i, R.c i * (x * R.v i) = x * (R.c i * R.v i) from fun _ => mul_left_comm _ _ _,
      ← mul_sum,sub_eq_zero] at ht
    exact ht
  have hh := B.div_mem (hm R.u R.hu) (hm R.v R.hv)
  rw [he,mul_div_assoc,mul_div_cancel_right₀ _ (div_ne_zero R.fraction.2.1 hn)] at hh
  exact hh

end Short

theorem support_of_fraction (hk : ∀ a : k, algebraMap k E a ∈ A)
    (hx : x ∈ hull A (H : Set E)) :
    ∃ T : Set E, T.Finite ∧ T ⊆ A ∧
      ∀ (B : IntermediateField k E), B.LinearDisjoint H → A ≤ B.toSubfield →
      ∀ P : Subfield E, (∀ a : k, algebraMap k E a ∈ P) → P ≤ B.toSubfield →
      (x ∈ hull P (H : Set E) ↔ T ⊆ P) := by
  obtain ⟨R⟩ := shortest_fraction (H := H.toSubfield) hx
  have hh : R.s.Nonempty := by
    by_contra h
    exact R.fraction.2.1 (by simp [lin,Finset.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨j,hj⟩ := hh
  let f := fun i => R.c i / R.c j
  refine ⟨f '' (R.s : Set R.J),R.s.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact A.div_mem (R.fraction.1 i) (R.fraction.1 j)
  intro B hd ha P hp hb
  constructor
  · rintro h _ ⟨i,hi,rfl⟩
    exact R.ratio_in hd hk ha hx hp hb h hj hi
  exact fun h => R.recover hj fun i hi => h (Set.mem_image_of_mem _ hi)

end Pythagorean.Faces

