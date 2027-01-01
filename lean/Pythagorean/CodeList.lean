import Pythagorean.CodeCommon

/-!
# One measurable list over the original base for all positions
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

namespace Catalogue

variable (F : Catalogue A P)


theorem common_known :
    ∀ᵐ x ∂A.μ, ∀ᵐ v ∂state A x, state A v = state A x ∧ ∀ c, F.common x c → F.common v c := by
  have he : ∀ᵐ x ∂A.μ, ∀ᵐ v ∂state A x, state A v = state A x :=
    known_law A.closed.1 (ν := state A) fun _ h => mass_meas A.closed.1 (sample_meas h)
  have hf (i : Position) : ∀ᵐ x ∂A.μ, ∀ᵐ v ∂state A x, drawLaw A P i v = drawLaw A P i x :=
    known_law A.closed.1 (ν := drawLaw A P i) fun _ h =>
      slot_mass A.closed.1 (A.triple P).law i (sample_meas h)
  filter_upwards [he,ae_all_iff.mpr hf] with x hx hh
  filter_upwards [hx,ae_all_iff.mpr hh] with v hv hw
  exact ⟨hv,fun _ => F.common_of_same hw⟩

def Lists (L : ℕ → A.X → Name) : Prop :=
  (∀ n, Measurable[A.U,inferInstance] (L n)) ∧
    ∀ᵐ x ∂A.μ, ∀ c, F.common x c → ∃ j, L j x = c

theorem list_common (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∃ L, F.Lists L := by
  let R (j : ℕ) (x : A.X) (c : Name) := F.common x c ∧ Near (state A x) j c
  have he (j : ℕ) : ∃ g : A.X → Name, Measurable[A.U,inferInstance] g ∧
      ∀ᵐ x ∂A.μ, ∀ c, R j x c → g x = c := by
    have hm : MeasurableSet {p : A.X × Name | R j p.1 p.2} :=
      (F.common_meas measurable_fst measurable_snd).inter
        (near_meas (ν := fun p : A.X × Name => state A p.1)
          ((state A).measurable.comp measurable_fst) measurable_snd j)
    have hu : ∀ᵐ x ∂A.μ, ∀ c e, R j x c → R j x e → c = e := by
      filter_upwards [F.common_valid,F.common_separated hs hp hc] with x hx ht c e h₁ h₂
      exact (ht c e h₁.1 h₂.1).ball (hx c h₁.1) (hx e h₂.1) h₁.2 h₂.2
    obtain ⟨f,hf,ht⟩ := select_ae (r := R j) hm hu
    refine lower_selection (r := R j) A.closed.1 hf ht ?_
    filter_upwards [F.common_known] with x hx
    filter_upwards [hx] with v hv c h
    exact ⟨hv.2 c h.1,by rw [hv.1]; exact h.2⟩
  choose L hm hl using he
  refine ⟨L,hm,?_⟩
  filter_upwards [ae_all_iff.mpr hl] with x hx c he'
  obtain ⟨j,hj⟩ := ball_exists (state A x) c
  exact ⟨j,hx j c ⟨he',hj⟩⟩

theorem all_listed (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    {L : ℕ → A.X → Name} (hl : F.Lists L) :
    ∀ᵐ y ∂(A.triple P).law, ∀ a c, Valid (states A y a.i) c →
      Exact (fibre A P y) a (decode c) →
        F.common (a.i.view y) c ∧ ∃ n, L n (a.i.view y) = c := by
  have hm (i : Position) := (i.marginal (A.triple P)).quasiMeasurePreserving.ae hl.2
  filter_upwards [F.available_iff hs hp,ae_all_iff.mpr (F.available_occurs hs hp hc),
    ae_all_iff.mpr hm] with y hy hz ht a c hv he
  have h : F.common (a.i.view y) c := ⟨a,hz a c ((hy a c).mpr ⟨hv,he⟩)⟩
  exact ⟨h,ht a.i c h⟩

end Catalogue
end Pythagorean.Codes

