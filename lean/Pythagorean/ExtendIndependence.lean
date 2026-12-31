import Pythagorean.FieldProjection
import Pythagorean.ProjectionAlgebra

/-!
# Linear independence over a subfield after adjoining auxiliary parameters
-/

noncomputable section

namespace Pythagorean.Faces

open Set Finset

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {A H : IntermediateField k E} {L : Subfield E} {J : Type}

theorem denom_finite [Fintype J] {Y : Set E} (c : J → E) (hc : ∀ j, c j ∈ hull L Y) :
    ∃ d ∈ Algebra.adjoin L Y, d ≠ (0:E) ∧ ∀ j, d*c j ∈ Algebra.adjoin L Y := by
  classical
  choose e he hn hw using fun j => denominator (hc j)
  refine ⟨∏ j, e j,prod_mem fun j _ => he j,prod_ne_zero_iff.mpr fun j _ => hn j,?_⟩
  intro j
  rw [← prod_erase_mul _ _ (Finset.mem_univ j),mul_assoc]
  exact mul_mem (prod_mem fun i _ => he i) (hw j)

theorem independent_finite_after_adjoining [Fintype J] (hd : A.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ L) (hl : L ≤ A.toSubfield)
    {x : J → E} (hx : ∀ j, x j ∈ A) (hi : LinearIndependent L x) :
    LinearIndependent (hull L (H : Set E)) x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  by_contra hn
  obtain ⟨d,_,hd',hc⟩ := denom_finite (fun j => (c j : E)) (fun j => (c j).property)
  have hn' : (c i:E) ≠ 0 := fun h => hn (Subtype.ext h)
  obtain ⟨φ,hφ,ha,hb⟩ := projection hd hk (mul_ne_zero hd' hn')
  let a := fun j => (⟨φ (d*(c j:E)),project_adjoin (A := A.toSubfield) (H := H.toSubfield)
    φ hl ha hb (hc j)⟩ : L)
  have hh : ∑ j, a j • x j = 0 := by
    have hu : ∑ j, φ (d*((c j:E)*x j)) = 0 := by
      rw [← map_sum,← mul_sum]
      have hw : ∑ j, (c j:E)*x j = 0 := by
        simp only [Algebra.smul_def] at he
        exact he
      rw [hw,mul_zero,map_zero]
    refine Eq.trans (sum_congr rfl (fun j _ => ?_)) hu
    rw [Algebra.smul_def]
    change φ (d*(c j:E))*x j = _
    rw [← mul_assoc,mul_comm (d*(c j:E)),ha _ (hx j),mul_comm]
  exact hφ (congrArg Subtype.val (Fintype.linearIndependent_iff.mp hi a hh i))

theorem independent_after_adjoining (hd : A.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ L) (hl : L ≤ A.toSubfield)
    {x : J → E} (hx : ∀ j, x j ∈ A) (hi : LinearIndependent L x) :
    LinearIndependent (hull L (H : Set E)) x := by
  apply linearIndependent_iff_finset_linearIndependent.mpr
  exact fun s => independent_finite_after_adjoining hd hk hl (fun j => hx j.val)
    (hi.comp (Subtype.val : s → J) Subtype.val_injective)

end Pythagorean.Faces

