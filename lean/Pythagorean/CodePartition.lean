import Pythagorean.CodeSections

/-!
# The exact names at each position are precisely the indicated types
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)


theorem position_iff (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) {L : ℕ → A.X → Name} (hl : F.Lists L) :
    ∀ᵐ z ∂(A.triple P).law, ∀ (a : Components.Order) c,
      (Valid (states A z a.i) c ∧ Exact (fibre A P z) a (decode c)) ↔
      (F.common (a.i.view z) c ∧ F.active (F.tag (a.i.view z) c) z) := by
  letI : Countable (F.types L) := (F.types_countable hl).to_subtype
  have ht (τ : F.types L) := F.at_joining hs hp hc hl τ.property
  have hu (i : Position) := (i.marginal (A.triple P)).quasiMeasurePreserving.ae
    (F.common_types hs hp hc hl)
  filter_upwards [F.available_iff hs hp,F.all_listed hs hp hc hl,ae_all_iff.mpr ht,
    ae_all_iff.mpr hu] with z hz he hh hg a c
  have hv (h : F.common (a.i.view z) c) : F.available a z c ↔ F.active (F.tag (a.i.view z) c) z :=
    hh ⟨_,(hg a.i c h).2⟩ a c h rfl
  constructor
  · intro h
    have h' := (he a c h.1 h.2).1
    exact ⟨h',(hv h').mp ((hz a c).mpr h)⟩
  exact fun h => (hz a c).mp ((hv h.1).mpr h.2)

theorem for_component (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d, ∀ (a : Components.Order) c,
      (Valid (states A z a.i) c ∧ Exact (fibre A P z) a (decode c)) ↔
      (F.common (a.i.view z) c ∧ F.active (F.tag (a.i.view z) c) d) := by
  obtain ⟨L,hl⟩ := F.list_common hs hp hc
  have hi := invariants_le (Components.action A P)
  filter_upwards [passes hi (F.position_iff hs hp hc hl),
    same_kernel (μ := (A.triple P).law) hi] with d hd hh
  filter_upwards [hd,hh] with z hz ht a c
  change column A P z = column A P d at ht
  rw [hz]
  unfold active
  rw [ht]

end Catalogue
end Pythagorean.Codes

