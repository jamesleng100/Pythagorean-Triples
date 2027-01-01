import Pythagorean.CodeMoveTypes

/-!
# Equivariance of the membership type
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


theorem moves_preserve_tags (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (q : D) :
    ∀ᵐ x ∂A.μ, ∀ c e, F.common x c → Valid (state A (A.T.T q x)) e → Moved A q x c e →
      F.common (A.T.T q x) e ∧ F.tag x c = F.tag (A.T.T q x) e := by
  obtain ⟨L,hl⟩ := F.list_common hs hp hc
  letI : Countable (F.types L) := (F.types_countable hl).to_subtype
  have hu (r : D) := ae_all_iff.mpr fun τ : F.types L => ae_all_iff.mpr fun τ' : F.types L =>
    F.compare_events hs hp hc hl r τ.property τ'.property
  have ht := F.common_types hs hp hc hl
  have mp := (A.T.preserves q).quasiMeasurePreserving
  filter_upwards [F.common_move hs hp q,ht,mp.ae ht,hu q,mp.ae (hu q⁻¹),move_state A q]
    with x h₀ hx hv h₁ h₂ h₃ c e hc' he hm
  have hh := h₀ c e hc' he hm
  have hτ := (hx c hc').2
  have hτ' := (hv e hh).2
  have hf := h₁ ⟨_,hτ⟩ ⟨_,hτ'⟩ c e ⟨hc',rfl⟩ ⟨hh,rfl⟩ hm
  have hr := h₂ ⟨_,hτ'⟩ ⟨_,hτ⟩ e c ⟨hh,rfl⟩
    (by rw [← A.T.mul,inv_mul_cancel,A.T.one]; exact ⟨hc',rfl⟩) (hm.symm h₃)
  refine ⟨hh,F.events_separate hs hp hc hl hτ hτ' ?_⟩
  filter_upwards [hf,hr] with d hd hd'
  exact propext ⟨hd',hd⟩

theorem moves_preserve_layers (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (q : D) :
    ∀ᵐ x ∂A.μ, ∀ τ c e, Valid (state A x) c → Valid (state A (A.T.T q x)) e →
      Moved A q x c e → (F.layer τ x c ↔ F.layer τ (A.T.T q x) e) := by
  filter_upwards [F.moves_preserve_tags hs hp hc q,F.common_pull hs hp q] with x ht hu τ c e hv hw hm
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨hc',he⟩ := ht c e h hw hm
    exact ⟨hc',he.symm.trans h'⟩
  rintro ⟨h,h'⟩
  have hc' := hu c e hv hm h
  exact ⟨hc',(ht c e hc' hw hm).2.trans h'⟩

end Catalogue
end Pythagorean.Codes

