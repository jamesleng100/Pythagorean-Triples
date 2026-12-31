import Pythagorean.JoinDifferential
import Pythagorean.FinitePowers
import Pythagorean.SeparableJoin

/-!
# Extending a derivation through a separable closure

Adjoin the separable closure of the field of p-th powers with derivative
zero. Linear disjointness gives a derivation on the compositum. Every
element separable over the initial field belongs to this compositum.
-/

noncomputable section

namespace Pythagorean.Faces

variable {E : Type} [Field E] {L A : Subfield E} {d e : E → E}
    {p : ℕ} [Fact p.Prime] [CharP E p]

theorem pure_disjoint_sep (ha : L ≤ A) (h : Pure p L A) :
    (Subfield.extendScalars ha).LinearDisjoint (separableClosure L E) := by
  let W := Subfield.extendScalars ha
  let : IsPurelyInseparable L W := by
    apply (isPurelyInseparable_iff_pow_mem L p).mpr
    intro t
    obtain ⟨n,hn⟩ := h _ t.property
    refine ⟨n,⟨_,hn⟩,?_⟩
    apply W.val.injective
    rw [map_pow]
    rfl
  exact ((separableClosure L E).linearDisjoint_of_isPurelyInseparable_of_isSeparable W).symm

theorem extend_separable (p : ℕ) [Fact p.Prime] [CharP E p] (h : DifferentialOn A d) :
    ∃ f : E → E, DifferentialOn (sep A) f ∧ ∀ x ∈ A, f x = d x := by
  let L := powered p 1 A
  let B := hull A (sep L : Set E)
  have hd := pure_disjoint_sep (powered_le 1) (pure_over_powered p 1 A)
  obtain ⟨f,hf,ha,_⟩ := join_differential hd h (h.kills_powered (p := p))
  have ht : sep A ≤ B := by
    intro x hx
    have hh : x^(p^1) ∈ sep L :=
      map_sep (iterateFrobenius E p 1) (fun t ht => Subfield.mem_map.mpr ⟨t,ht,rfl⟩) hx
    exact pure_and_separable (p := p) ⟨1,subset_hull hh⟩ (sep_mono base_le_hull hx)
  exact ⟨f,hf.mono ht,ha⟩

theorem extend_sc (p : ℕ) [Fact p.Prime] [CharP E p]
    {k : Subfield E} {U V : IntermediateField k E} (hd : U.LinearDisjoint V)
    (h : DifferentialOn U.toSubfield d) (hk : Kills k d)
    (h' : DifferentialOn V.toSubfield e) (hk' : Kills k e) :
    ∃ f : E → E, DifferentialOn (sc U.toSubfield V.toSubfield) f ∧
      (∀ x ∈ U, f x = d x) ∧ (∀ x ∈ V, f x = e x) := by
  obtain ⟨g,hg,h₁,h₂⟩ := both_differentials hd h hk h' hk'
  obtain ⟨f,hf,h₃⟩ := extend_separable p hg
  exact ⟨f,hf,fun _ hx => (h₃ _ (base_le_hull hx)).trans (h₁ _ hx),
    fun _ hx => (h₃ _ (subset_hull hx)).trans (h₂ _ hx)⟩

end Pythagorean.Faces

