import Pythagorean.CodeMoveLaw
import Pythagorean.CodePartition

/-!
# A line and its translate have the same membership pattern

Compare two fixed types at a time. As there are countably many
types one can impose the comparisons simultaneously on almost
every base point. This avoids choosing a transport map in advance.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

namespace Catalogue

variable (F : Catalogue A P)


theorem common_pull (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (q : D) :
    ∀ᵐ x ∂A.μ, ∀ c e, Valid (state A x) c → Moved A q x c e →
      F.common (A.T.T q x) e → F.common x c := by
  have hh (i : Position) := draw A.closed.1 (i.marginal (A.triple P)) (move_available F hs hp q)
  filter_upwards [ae_all_iff.mpr hh,ae_all_iff.mpr (same_state A P),ae_all_iff.mpr (move_draw A P q)]
    with x hx hy hz c e hc he ht
  obtain ⟨a,ha⟩ := ht
  refine ⟨a,?_⟩
  intro hn
  apply ha
  refine transfer_ae (hz a.i) ?_
  filter_upwards [hx a.i,hy a.i,hn] with y h₁ h₂ h₃ h₄
  apply h₃
  apply h₁ a c e _ _ h₄
  · rw [h₂]
    exact hc
  unfold Moved
  change state A (a.i.view y) = state A x at h₂
  rw [h₂]
  exact he

theorem common_move (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (q : D) :
    ∀ᵐ x ∂A.μ, ∀ c e, F.common x c → Valid (state A (A.T.T q x)) e →
      Moved A q x c e → F.common (A.T.T q x) e := by
  filter_upwards [move_state A q,(A.T.preserves q).quasiMeasurePreserving.ae (F.common_pull hs hp q⁻¹)]
    with x hx ht c e hc he hh
  exact ht e c he (hh.symm hx) (by rwa [← A.T.mul,inv_mul_cancel,A.T.one])

variable [Nonempty A.X] {L : ℕ → A.X → Name}

theorem compare_events (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (hl : F.Lists L) (q : D) {τ τ' : Tag A P} (hτ : τ ∈ F.types L) (hτ' : τ' ∈ F.types L) :
    ∀ᵐ x ∂A.μ, ∀ c e, F.layer τ x c → F.layer τ' (A.T.T q x) e → Moved A q x c e →
      ∀ᵐ d ∂(A.triple P).law, F.active τ' d → F.active τ d := by
  let a := Components.Order.natural
  have hw (d : Three A.X) (hd : Good A P d)
      (h₁ : ∀ᵐ z ∂column A P d, F.memberTest τ a z (F.active τ d))
      (h₂ : ∀ᵐ z ∂column A P d, F.memberTest τ' a z (F.active τ' d))
      (h₃ : ∀ᵐ z ∂column A P d, ∀ (b : Components.Order) c e,
        Valid (states A z b.i) c → Moved A q (b.i.view z) c e →
          F.available b (shift A P q z) e → F.available b z c) :
      ∀ᵐ x ∂A.μ, ∀ c e, F.layer τ x c → F.layer τ' (A.T.T q x) e → Moved A q x c e →
        F.active τ' d → F.active τ d := by
    refine transfer_ae (hd.marginal a.i) ?_
    filter_upwards [h₁,(hd.mp q).quasiMeasurePreserving.ae h₂,h₃,
      (hd.marginal a.i).quasiMeasurePreserving.ae F.common_valid] with z hz ht hu hv c e h h' he ha
    have ht' : F.memberTest τ' a (shift A P q z) (F.active τ' d) := ht
    unfold memberTest at ht'
    rw [view_shift] at ht'
    exact (hz c h.1 h.2).mp (hu a c e (hv c h.1) he ((ht' e h'.1 h'.2).mpr ha))
  by_cases he : ∀ᵐ d ∂(A.triple P).law, F.active τ' d → F.active τ d
  · exact Eventually.of_forall fun _ _ _ _ _ _ => he
  have hu := passes (invariants_le (Components.action A P)) (move_available F hs hp q)
  have h : ∀ᵐ d ∂(A.triple P).law, ∀ᵐ x ∂A.μ, ∀ c e, F.layer τ x c →
      F.layer τ' (A.T.T q x) e → Moved A q x c e → F.active τ' d → F.active τ d := by
    filter_upwards [good_components A hs hp,F.membership hs hp hc hl hτ a,
      F.membership hs hp hc hl hτ' a,hu] with d hd h₁ h₂ h₃
    exact hw d hd h₁ h₂ h₃
  have hn : ∃ d, ¬ (F.active τ' d → F.active τ d) ∧ ∀ᵐ x ∂A.μ, ∀ c e, F.layer τ x c →
      F.layer τ' (A.T.T q x) e → Moved A q x c e → F.active τ' d → F.active τ d := by
    by_contra h'
    apply he
    filter_upwards [h] with d hd
    by_contra hv
    exact h' ⟨d,hv,hd⟩
  obtain ⟨d,hd,h'⟩ := hn
  filter_upwards [h'] with x hx c e h₁ h₂ h₃
  exact (hd (hx c e h₁ h₂ h₃)).elim

end Catalogue
end Pythagorean.Codes

