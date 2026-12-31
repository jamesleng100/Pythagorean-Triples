import Pythagorean.QuotientRule
import Pythagorean.MixedFields

/-!
# Independent subfields allow arbitrary derivations on the two sides
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {k : Subfield E} {A H : IntermediateField k E} {d e : E → E}

theorem join_differential (hd : A.LinearDisjoint H)
    (h : DifferentialOn A.toSubfield d) (hk : Kills k d) :
    ∃ f : E → E, DifferentialOn (hull A.toSubfield (H : Set E)) f ∧
      (∀ x ∈ A, f x = d x) ∧ Kills H.toSubfield f := by
  obtain ⟨g,hg⟩ := extend_differential_linear hd h hk
  let R := (Algebra.adjoin A.toSubfield (H : Set E)).toSubring
  have hm : HasProductRule R g.toAddMonoidHom :=
    fun _ hx _ hy => linear_product_rule g h hg hx hy
  obtain ⟨f,hf,h₁⟩ := quotient_rule (F := hull A.toSubfield (H : Set E)) hm
    (fun _ hx => denominator hx)
  refine ⟨f,hf,?_,?_⟩
  · intro x hx
    have hr : x ∈ R := (Algebra.adjoin A.toSubfield (H : Set E)).algebraMap_mem ⟨_,hx⟩
    exact (h₁ x (base_le_hull hx) hr).trans (hg _ hx)
  intro x hx
  have hr : x ∈ R := Algebra.subset_adjoin hx
  have he : g (x*1) = x*g 1 := g.map_smul (⟨x,hx⟩ : H) (1:E)
  rw [mul_one,hg _ A.one_mem,h.map_one,mul_zero] at he
  exact (h₁ x (subset_hull hx) hr).trans he

set_option maxHeartbeats 1100000 in
theorem both_differentials (hd : A.LinearDisjoint H)
    (h : DifferentialOn A.toSubfield d) (hk : Kills k d)
    (h' : DifferentialOn H.toSubfield e) (hk' : Kills k e) :
    ∃ f : E → E, DifferentialOn (hull A.toSubfield (H : Set E)) f ∧
      (∀ x ∈ A, f x = d x) ∧ (∀ x ∈ H, f x = e x) := by
  obtain ⟨f,hf,ha,hb⟩ := join_differential hd h hk
  obtain ⟨g,hg,hc,hd⟩ := join_differential hd.symm h' hk'
  have ht : hull H.toSubfield (A : Set E) = hull A.toSubfield (H : Set E) :=
    hull_comm H.toSubfield A.toSubfield
  rw [ht] at hg
  exact ⟨f+g,hf.sum hg,fun _ hx => by rw [Pi.add_apply,ha _ hx,hd _ hx,add_zero],
    fun _ hx => by rw [Pi.add_apply,hb _ hx,hc _ hx,zero_add]⟩

end Pythagorean.Faces

