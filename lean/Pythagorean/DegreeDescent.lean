import Pythagorean.FieldProjection
import Pythagorean.ProjectionAlgebra
import Pythagorean.StackedSamples

/-!
# Descent with no loss in the degree of the equation
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Set

variable {k E : Type} [Field k] [Field E] [Algebra k E]
  {A H : IntermediateField k E} {L : Subfield E} {n : ℕ} {x : E}

def Projects (U V F : Subfield E) :=
  ∀ t : E, t ≠ 0 → ∃ φ : E →+ E, φ t ≠ 0 ∧
    (∀ a ∈ U, ∀ z, φ (a*z) = a*φ z) ∧ ∀ y ∈ V, φ y ∈ F

theorem Projects.descent {U V F : Subfield E} (hd : Projects U V F) (hf : F ≤ L)
    (hl : L ≤ U) (hx : x ∈ U)
    (h : Bounded (hull L (V : Set E)) x n) : Bounded L x n := by
  obtain ⟨p,hp,hle,he⟩ := h
  let m := p.natDegree
  let c := fun j => (p.coeff j : E)
  have hn : c m ≠ 0 := fun h => leadingCoeff_ne_zero.mpr hp (Subtype.ext h)
  obtain ⟨d,_,hd',hc⟩ := common_denominator c (fun j => (p.coeff j).property) (m+1)
  obtain ⟨φ,hφ,ha,hb⟩ := hd _ (mul_ne_zero hd' hn)
  have ht (j : ℕ) : φ (d*c j) ∈ L := by
    by_cases hj : j < m+1
    · exact project_adjoin (A := U) (H := V) φ hl ha (fun _ h => hf (hb _ h)) (hc j hj)
    have hz : c j = 0 := by
      rw [show c j = (p.coeff j:E) from rfl,coeff_eq_zero_of_natDegree_lt (by change m < j; omega)]
      rfl
    rw [hz,mul_zero,map_zero]
    exact L.zero_mem
  let a := fun j => (⟨φ (d*c j),ht j⟩ : L)
  have hne : a m ≠ 0 := fun h => hφ (congrArg Subtype.val h)
  refine ⟨witness (m+1) a,witness_nonzero (Nat.lt_succ_self m) hne,?_,?_⟩
  · refine le_trans ?_ hle
    rw [witness,Finset.sum_range_succ]
    apply natDegree_add_le_of_degree_le
    · exact witness_degree m a
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])
  rw [aeval_def,eval_witness]
  rw [aeval_def,eval₂_eq_sum_range] at he
  have hsum : ∑ j ∈ Finset.range (m+1), c j * x^j = 0 := he
  have h' := congrArg (fun y => φ (d*y)) hsum
  change φ (d * (∑ j ∈ Finset.range (m+1), c j * x^j)) = φ (d*0) at h'
  rw [mul_zero,map_zero,Finset.mul_sum,map_sum] at h'
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h'
  change φ (d*c j) * x^j = φ (d*(c j*x^j))
  rw [← mul_assoc,mul_comm (d*c j),ha _ (_root_.pow_mem hx j),mul_comm]

theorem degree_descent (hd : A.LinearDisjoint H) (hk : ∀ a : k, algebraMap k E a ∈ L)
    (hl : L ≤ A.toSubfield) (hx : x ∈ A)
    (h : Bounded (hull L (H : Set E)) x n) : Bounded L x n := by
  have hh : Projects A.toSubfield H.toSubfield L := fun _ h => projection hd hk h
  exact hh.descent le_rfl hl hx h

theorem descent_from_rank [IsAlgClosed E] {F : Subfield E} {S T : Set E}
    (hs : S.Finite) (ht : T.Finite)
    (hr : (geom F).eRk S + (geom F).eRk T ≤ (geom F).eRk (S ∪ T))
    (hk : constants F ≤ L) (hl : (L : Set E) ⊆ acl F S)
    (hx : x ∈ acl F S) (h : Bounded (hull L (acl F T)) x n) : Bounded L x n := by
  have he : acl F T = (overConstants F T : Set E) :=
    Set.ext fun _ => mem_constant_closure.symm
  rw [he] at h
  exact degree_descent (closures_disjoint hs ht hr) (fun a => hk a.property)
    (fun _ h => mem_constant_closure.mpr (hl h)) (mem_constant_closure.mpr hx) h

end Pythagorean.Faces

