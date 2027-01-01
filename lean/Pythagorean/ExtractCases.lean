import Pythagorean.ExtractLibrary

/-!
# A common middle name either has a partner of its type or gives no correlation
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines Extraction
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)

theorem partner_or_silent (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ y ∂(A.triple P).law, ∀ τ c, F.layer τ (mid y) c →
      (∃ t, Ready A P y t ∧ t.2.1 = c ∧ F.layer τ (left y) t.1) ∨
      vector (state A (mid y)) c ∈ (tested (fibre A P y) (states A y) middle)ᗮ := by
  filter_upwards [regular_fibre A hs hp,F.typical hs hp hc,exact_annihilator hs hp hc middle,
    (A.triple P).snd.quasiMeasurePreserving.ae (F.common_separated hs hp hc)]
    with y hy ht hu hv τ c h
  by_cases he : ∃ t, Ready A P y t ∧ t.2.1 = c
  · obtain ⟨t,hr,rfl⟩ := he
    exact Or.inl ⟨t,hr,rfl,ht.common t hr .first,((ht.preserves t hr).2 .first .second).trans h.2⟩
  right
  apply hu
  intro f e
  obtain ⟨t,hl,hm⟩ := legal_of_exact hy e
  obtain ⟨v,hr,rfl⟩ := hl.natural
  apply multiple_zero hm.symm
  have hz := (hv v.2.1 c (ht.common v hr .second) h.1).resolve_left
    (fun heq => he ⟨v,hr,heq⟩)
  rw [form_eq (vector_ae _ _) (vector_ae _ _)] at hz
  exact hz

end Catalogue

end Pythagorean.Codes

