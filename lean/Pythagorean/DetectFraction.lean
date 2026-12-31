import Pythagorean.FractionRigidity
import Pythagorean.RelativeProjection

/-!
# Detecting the field of a mixed coefficient

The ratios in any shortest representation are forced into
every permitted field of definition, even after enlarging
the first independent field.
-/

noncomputable section

namespace Pythagorean.Faces.Short

open Finset

variable {E k : Type} [Field E] [Field k] [Algebra k E]
    {A P : Subfield E} {B H : IntermediateField k E} {x : E}

variable (R : Short A H.toSubfield x)

theorem project_row {L : Subfield E} (hx : x ∈ hull L (H : Set E))
    (φ : E →+ E) (hφ : ∀ a ∈ hull L (H : Set E), ∀ t, φ (a*t) = a * φ t)
    {d : R.J → E} (hd : lin R.s d R.row = 0) :
    lin R.s (φ ∘ d) R.row = 0 := by
  have hh (i : R.J) : R.row i ∈ hull L (H : Set E) :=
    sub_mem (subset_hull (R.hu i)) (mul_mem hx (subset_hull (R.hv i)))
  have hu := congrArg φ hd
  rw [lin,map_sum,map_zero] at hu
  exact Eq.trans (sum_congr rfl fun i _ => by
    rw [Function.comp_apply,mul_comm,← hφ _ (hh i),mul_comm]) hu

theorem rigid_over (h : B.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ A) (ha : A ≤ B.toSubfield)
    (hx : x ∈ hull A (H : Set E))
    (d : R.J → E) (hd : ∀ i, d i ∈ B) (he : lin R.s d R.row = 0)
    {j : R.J} (hj : j ∈ R.s) (hz : d j = 0) :
    ∀ i ∈ R.s, d i = 0 := by
  intro i hi
  by_contra hn
  obtain ⟨φ,hφ,h₁,h₂⟩ := relative_projection h hk ha hn
  exact hφ (R.rigid (φ ∘ d) (fun r => h₂ _ (hd r)) (R.project_row hx φ h₁ he)
    hj (by simp [hz]) i hi)

theorem ratio_in (h : B.LinearDisjoint H)
    (hk : ∀ a : k, algebraMap k E a ∈ A) (ha : A ≤ B.toSubfield)
    (hx : x ∈ hull A (H : Set E))
    (hp : ∀ a : k, algebraMap k E a ∈ P) (hb : P ≤ B.toSubfield)
    (hy : x ∈ hull P (H : Set E)) {j i : R.J} (hj : j ∈ R.s) (hi : i ∈ R.s) :
    R.c i / R.c j ∈ P := by
  have hn := R.nondegenerate R.fraction hj
  obtain ⟨φ,hφ,h₁,h₂⟩ := relative_projection h hp hb hn
  have hc (i : R.J) : R.c i ∈ B := ha (R.fraction.1 i)
  have hu (i : R.J) : φ (R.c i) ∈ P := h₂ _ (hc i)
  let z := R.c j / φ (R.c j)
  let d := fun l => R.c l - z * φ (R.c l)
  have hz : z ∈ B := B.div_mem (hc j) (hb (hu j))
  have hd (l) : d l ∈ B := B.sub_mem (hc l) (B.mul_mem hz (hb (hu l)))
  have he : lin R.s d R.row = 0 := by
    have hm : lin R.s R.c R.row = 0 := R.fraction.2.2
    change lin R.s (fun l => R.c l - z*(φ ∘ R.c) l) R.row = 0
    rw [lin_sub_mul,hm,R.project_row hy φ h₁ hm,mul_zero,sub_zero]
  have hh := R.rigid_over h hk ha hx d hd he hj
    (by unfold d z; rw [div_mul_cancel₀ _ hφ,sub_self]) i hi
  have heq : R.c i / R.c j = φ (R.c i) / φ (R.c j) := by
    apply (div_eq_iff hn).mpr
    have hw : R.c i = R.c j / φ (R.c j) * φ (R.c i) := sub_eq_zero.mp hh
    exact hw.trans (by ring)
  rw [heq]
  exact P.div_mem (hu i) (hu j)

end Pythagorean.Faces.Short

