import Pythagorean.IndependentClosures

/-!
# Coordinate projections which take auxiliary values to constants

Choose the basis after specifying an element which must have
a nonzero coordinate. This avoids choosing any splitting field.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Module

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {A H : IntermediateField k E} {L : Subfield E}

theorem projection (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ L)
    {x : E} (hx : x ≠ 0) :
    ∃ φ : E →+ E, φ x ≠ 0 ∧
      (∀ a ∈ A, ∀ t, φ (a*t) = a*φ t) ∧ ∀ y ∈ H, φ y ∈ L := by
  classical
  let b := Module.Free.chooseBasis k H
  have hi := (hd.linearIndependent_right b.linearIndependent).linearIndepOn_id
  let c := Basis.extend hi
  obtain ⟨j,hj⟩ : ∃ j, c.coord j x ≠ 0 :=
    not_forall.mp (fun h => hx (c.forall_coord_eq_zero_iff.mp h))
  let φ := A.val.toRingHom.toAddMonoidHom.comp (c.coord j).toAddMonoidHom
  have hp : ∀ a ∈ A, ∀ t, φ (a*t) = a*φ t := by
    intro a ha t
    let a' : A := ⟨a,ha⟩
    change A.val (c.coord j (a' • t)) = A.val a' * A.val (c.coord j t)
    rw [map_smul,smul_eq_mul,map_mul]
  refine ⟨φ,fun h => hj (A.val.injective (h.trans (map_zero A.val).symm)),hp,?_⟩
  intro y hy
  let z : H := ⟨y,hy⟩
  have hz : z ∈ Submodule.span k (range b) := by rw [b.span_eq]; exact Submodule.mem_top
  change φ (H.val z) ∈ L
  clear_value z
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨u,hu⟩ : H.val (b i) ∈ range c := by
      rw [show c = Basis.extend hi from rfl,Basis.range_extend]
      exact hi.subset_extend _ (mem_range_self i)
    rw [← hu]
    change A.val (c.repr (c u) j) ∈ L
    rw [c.repr_self_apply]
    split <;> simp
  | zero => simp
  | add u v _ _ h₁ h₂ =>
    rw [map_add,map_add]
    exact L.add_mem h₁ h₂
  | smul r u _ hu =>
    rw [map_smul,Algebra.smul_def,hp _ (A.algebraMap_mem r)]
    exact L.mul_mem (hk r) hu

end Pythagorean.Faces

