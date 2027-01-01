import Pythagorean.CodeCatalogue
import Pythagorean.CodeDecision
import Pythagorean.CodeMeet
import Pythagorean.CrossMembership
import Pythagorean.CrossDouble

/-!
# Conditional membership decisions in a fixed ergodic component

The horizontal match is given in the natural order. The vertical
order is arbitrary, so all three vertical positions are covered.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

namespace Catalogue

variable (F : Catalogue A P)


def Accurate (z : Three A.X) : Prop :=
  ∀ a c, F.available a z c ↔ Valid (states A z a.i) c ∧ Exact (fibre A P z) a (decode c)

theorem accurate (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    ∀ᵐ d ∂(A.triple P).law, ∀ᵐ z ∂column A P d, F.Accurate z :=
  passes (invariants_le (Components.action A P)) (F.available_iff hs hp)

abbrev Ready (A : System) (P : Ultrafilter Five) (y : Three A.X) (t : Tuple) :=
  Legal (fibre A P y) (states A y) Components.Order.natural t

theorem vote_agrees {v : Three (Three A.X)} {σ : Measure (Three (Three A.X))}
    [IsProbabilityMeasure σ] (a : Components.Order) {t : Tuple} (hs : SquareLaws A P σ v)
    (hv : ∀ k : Position, F.Accurate (k.view v)) (ht : Ready A P (row a.i v) t) :
    (F.available a (left v) t.1 ↔ F.available a (mid v) t.2.1) ∧
      (F.available a (left v) t.1 ↔ F.available a (right v) t.2.2) := by
  have he (k : Position) : states A (row a.i v) k = states A (k.view v) a.i := by
    unfold states
    rw [cell]
  have h₁ : Valid (states A (Position.first.view v) a.i) t.1 := by rw [← he]; exact ht.1
  have h₂ : Valid (states A (Position.second.view v) a.i) t.2.1 := by rw [← he]; exact ht.2.1
  have h₃ : Valid (states A (Position.third.view v) a.i) t.2.2 := by rw [← he]; exact ht.2.2.1
  have h (k : Position) (c : Name) (h : Valid (states A (k.view v) a.i) c) :
      F.available a (k.view v) c ↔ Exact (fibre A P (k.view v)) a (decode c) :=
    (hv k a c).trans (and_iff_right h)
  have hl : F.available a (left v) t.1 ↔ Exact (fibre A P (left v)) a (decode t.1) := h .first _ h₁
  have hm : F.available a (mid v) t.2.1 ↔ Exact (fibre A P (mid v)) a (decode t.2.1) := h .second _ h₂
  have hr : F.available a (right v) t.2.2 ↔ Exact (fibre A P (right v)) a (decode t.2.2) := h .third _ h₃
  rw [hl,hm,hr]
  exact all_agree hs a Components.Order.natural ht.matched

variable {d : Three A.X} (h : Good A P d)

theorem row_vote (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (he : ∀ᵐ v ∂h.matrixLaw, SquareLaws A P (h.matrixFibre v) v)
    (ha : ∀ᵐ z ∂column A P d, F.Accurate z) (a : Components.Order) :
    ∀ᵐ y ∂(A.triple P).law, ∀ t, Ready A P y t →
      Decision (slotLaw A.closed.1 (column A P d) a.i (left y))
        (slotLaw A.closed.1 (column A P d) a.i (mid y))
        (slotLaw A.closed.1 (column A P d) a.i (right y))
        (fun z => F.available a z t.1) (fun z => F.available a z t.2.1)
        (fun z => F.available a z t.2.2) := by
  have h₁ (k : Position) : ∀ᵐ v ∂h.matrixLaw, F.Accurate (k.view v) :=
    (k.marginal (h.system.triple P)).quasiMeasurePreserving.ae ha
  have hr : MeasurePreserving (row a.i) h.matrixLaw (A.triple P).law := (h.project a.i).joining P
  refine transfer_ae hr ?_
  filter_upwards [h.double_posterior hs hp hc a.i,ae_all_iff.mpr (h.single_posterior hs hp hc a.i),
    row_known h a.i,passes (rowBase_le A P a.i) (he.and (ae_all_iff.mpr h₁))] with v hv hv' hk hh t ht
  have hcell (k : Position) : slotLaw A.closed.1 (column A P d) a.i (k.view (row a.i v)) =
      conditional h.system.μ (observed A.closed.1 a.i) (k.view v) := by
    rw [cell,slot_at]
    rfl
  rw [show left (row a.i v) = Position.first.view (row a.i v) from rfl,
    show mid (row a.i v) = Position.second.view (row a.i v) from rfl,
    show right (row a.i v) = Position.third.view (row a.i v) from rfl,
    hcell .first,hcell .second,hcell .third]
  refine independent_decision (hv' .first) (hv' .second) (hv' .third) hv ?_
  filter_upwards [hk,hh] with w hw hw'
  apply F.vote_agrees a hw'.1 hw'.2
  unfold Ready
  rw [hw.1,hw.2]
  exact ht

end Catalogue
end Pythagorean.Codes

