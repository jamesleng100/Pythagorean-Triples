import Pythagorean.AmbientDifferential
import Pythagorean.ShortFraction

/-!
# Extending a derivation linearly over an independent field

First extend a basis and prescribe the given values on it. The product
rule on the generated algebra follows by bilinearity over the new field.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Module

variable {E : Type} [Field E] {k : Subfield E} {A H : IntermediateField k E} {d : E → E}

theorem extend_differential_linear (hd : A.LinearDisjoint H)
    (h : DifferentialOn A.toSubfield d) (hk : Kills k d) :
    ∃ g : E →ₗ[H] E, ∀ x ∈ A, g x = d x := by
  classical
  let b := Module.Free.chooseBasis k A
  have hi := (hd.linearIndependent_left b.linearIndependent).linearIndepOn_id
  let c := Basis.extend hi
  let g := c.constr H (fun i => d (c i))
  refine ⟨g,?_⟩
  intro y hy
  let z : A := ⟨y,hy⟩
  have hz : z ∈ Submodule.span k (range b) := by rw [b.span_eq]; exact Submodule.mem_top
  change g (A.val z) = d (A.val z)
  clear_value z
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨u,hu⟩ : A.val (b i) ∈ range c := by
      rw [show c = Basis.extend hi from rfl,Basis.range_extend]
      exact hi.subset_extend _ (mem_range_self i)
    rw [← hu]
    exact c.constr_basis H (fun i => d (c i)) u
  | zero => rw [map_zero,map_zero,h.map_zero]
  | add u v _ _ h₁ h₂ =>
    rw [map_add,map_add,h₁,h₂]
    exact (h.add u.property v.property).symm
  | smul r u _ hu =>
    have hr : (r:E) ∈ A := A.algebraMap_mem r
    have hg : g ((r:E) * A.val u) = (r:E) * g (A.val u) :=
      g.map_smul (algebraMap k H r) (A.val u)
    rw [map_smul,Algebra.smul_def]
    change g ((r:E)*A.val u) = d ((r:E)*A.val u)
    rw [hg,hu,h.mul (y := A.val u) hr u.property,hk _ r.property,zero_mul,zero_add]

theorem linear_product_rule_one (g : E →ₗ[H] E) {x y : E}
    (ha : ∀ t ∈ A, g (t*y) = g t*y + t*g y)
    (hx : x ∈ Algebra.adjoin A.toSubfield (H : Set E)) :
    g (x*y) = g x*y + x*g y := by
  obtain ⟨n,a,b,h₁,h₂,rfl⟩ := finite_algebra_sum (H := H.toSubfield) hx
  have hs (i : Fin n) (u : E) : g (u*b i) = g u*b i := by
    rw [mul_comm,mul_comm (g u)]
    exact g.map_smul (⟨_,h₂ i⟩ : H) u
  rw [Finset.sum_mul,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm,hs,ha _ (h₁ i),hs]
  ring

theorem linear_product_rule (g : E →ₗ[H] E) (h : DifferentialOn A.toSubfield d)
    (hg : ∀ x ∈ A, g x = d x) {x y : E}
    (hx : x ∈ Algebra.adjoin A.toSubfield (H : Set E))
    (hy : y ∈ Algebra.adjoin A.toSubfield (H : Set E)) :
    g (x*y) = g x*y + x*g y := by
  apply linear_product_rule_one g _ hx
  intro t ht
  rw [mul_comm t,add_comm,mul_comm t,mul_comm (g t)]
  apply linear_product_rule_one g _ hy
  intro s hs
  rw [hg _ (A.mul_mem hs ht),hg _ hs,hg _ ht,h.mul hs ht]

end Pythagorean.Faces

