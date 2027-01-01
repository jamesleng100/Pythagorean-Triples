import Pythagorean.CodeMembership

/-!
# Distinct types give distinct component events of positive measure
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Catalogue

variable (F : Catalogue A P)

open scoped ProbabilityTheory

variable {L : ℕ → A.X → Name}

theorem event_of_tag (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (hl : F.Lists L) {τ : Tag A P} (hτ : τ ∈ F.types L) (a : Components.Order) :
    τ a = ↑(F.active τ) := by
  have hw := F.type_witness hτ
  obtain ⟨v,⟨e,_,he⟩,_⟩ := meet_positive hw (Eventually.of_forall fun _ => trivial)
  have ht : ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d, F.Typical z :=
    passes (invariants_le (Components.action A P)) (F.typical hs hp hc)
  have hh := F.component_membership hs hp hc hl a v e
  rw [he] at hh
  refine (congrFun he.symm a).trans ?_
  change (↑(F.belongs a v e) : Germ (ae (A.triple P).law) Prop) = _
  apply Germ.coe_eq.mpr
  filter_upwards [good_components A hs hp,ht,hh] with d hd hv hu
  exact propext (F.active_iff a (hd.marginal a.i) hw hv hu).symm

theorem events_separate (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (hl : F.Lists L) {τ τ' : Tag A P} (hτ : τ ∈ F.types L)
    (hτ' : τ' ∈ F.types L) (he : F.active τ =ᵐ[(A.triple P).law] F.active τ') : τ = τ' := by
  funext a
  rw [F.event_of_tag hs hp hc hl hτ a,F.event_of_tag hs hp hc hl hτ' a]
  exact Germ.coe_eq.mpr he

theorem active_positive (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) {τ : Tag A P} (hτ : τ ∈ F.types L) :
    0 < (A.triple P).law {d | F.active τ d} := by
  by_contra! h
  have h₁ : ∀ᵐ d ∂(A.triple P).law, ¬ F.active τ d := by
    simpa only [ae_iff,not_not] using nonpos_iff_eq_zero.mp h
  have h₂ : ∀ᵐ d ∂(A.triple P).law, ∀ᵐ y ∂column A P d, ¬ F.carries τ y :=
    h₁.mono fun _ hd => not_not.mp hd
  have h₃ := Measure.ae_comp_of_ae_ae (κ := column A P) (F.carries_meas τ).compl h₂
  rw [show column A P ∘ₘ (A.triple P).law = (A.triple P).law from
    stationary (invariants_le (Components.action A P))] at h₃
  have he (i : Position) :=
    draw A.closed.1 (i.marginal (A.triple P)) ((F.typical hs hp hc).and h₃)
  apply F.type_witness hτ
  filter_upwards [ae_all_iff.mpr he,ae_all_iff.mpr (same_state A P)] with x hx hz
  rintro ⟨c,⟨a,ha⟩,hg⟩
  obtain ⟨y,hy,⟨h₄,h₅⟩,h₆⟩ := meet_positive ha ((hx a.i).and (hz a.i))
  obtain ⟨t,ht,rfl⟩ := (F.all_orders h₄.accurate a c).mp hy
  have hv := F.tag_on_state (x := a.i.view y) (x' := x) h₆ (a.i.view t)
  exact h₅ ((F.carries_iff h₄.covers τ).mpr ⟨t,ht,
    ((h₄.preserves t ht).2 .first a.i).trans (hv.1.trans hg)⟩)

end Catalogue
end Pythagorean.Codes

