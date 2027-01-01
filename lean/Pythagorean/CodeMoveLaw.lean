import Pythagorean.CodeMove
import Pythagorean.CodeOccurs

/-!
# Equivariance of the slot law and pullback of exact membership
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines

abbrev shift (A : System) (P : Ultrafilter Five) (q : D) := (Components.action A P).T q

theorem view_shift (A : System) (P : Ultrafilter Five) (q : D) (i : Position) (y : Three A.X) :
    i.view (shift A P q y) = A.T.T q (i.view y) := i.equivariant (A.lim P) q y

theorem move_exact {q : D} {y : Three A.X} {c e : Name} (a : Components.Order)
    (p : Pairs (fibre A P y) (states A y))
    (hp : MeasurePreserving (shift A P q) (fibre A P y) (fibre A P (shift A P q y)))
    (h : Moved A q (a.i.view y) c e) (he : Exact (fibre A P (shift A P q y)) a (decode e)) :
    Exact (fibre A P y) a (decode c) := by
  have hm := (A.T.preserves q).measurable
  have ht : Exact (fibre A P y) a (decode e ∘ A.T.T q) := by
    obtain ⟨χ,h₁,h₂,θ,h₃,h₄⟩ := he
    refine ⟨χ ∘ A.T.T q,h₁.comp hm,h₂.comp hm,θ ∘ A.T.T q,h₃.comp hm,?_⟩
    filter_upwards [hp.quasiMeasurePreserving.ae h₄] with t hv
    simpa only [view_shift,Function.comp_apply] using hv
  exact Exact.change p ht (decode_single c) h.multiple.symm

theorem move_available (F : Catalogue A P) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (q : D) : ∀ᵐ y ∂(A.triple P).law, ∀ (a : Components.Order) c e,
      Valid (states A y a.i) c → Moved A q (a.i.view y) c e →
      F.available a (shift A P q y) e → F.available a y c := by
  filter_upwards [regular_fibre A hs hp,F.available_iff hs hp,
    equivariant (A.Q_le P) (Q_closed A P).2.1 q] with y hy he hv a c e hc h hl
  exact (he a c).mpr ⟨hc,move_exact a hy hv h (F.sound hl).2⟩

theorem move_state (A : System) (q : D) : ∀ᵐ x ∂A.μ,
    MeasurePreserving (A.T.T q) (state A x) (state A (A.T.T q x)) :=
  equivariant A.closed.1 A.closed.2.1 q

theorem move_draw (A : System) (P : Ultrafilter Five) (q : D) (i : Position) :
    ∀ᵐ x ∂A.μ, MeasurePreserving (shift A P q) (drawLaw A P i x) (drawLaw A P i (A.T.T q x)) := by
  have hi : (Components.action A P).Invariant (A.U.comap i.view) := by
    rintro r _ ⟨S,hS,rfl⟩
    refine ⟨A.T.T r ⁻¹' S,A.closed.2.1 r S hS,?_⟩
    ext y
    simp only [Set.mem_preimage,i.equivariant (A.lim P)]
  refine transfer_ae (i.marginal (A.triple P)) ?_
  filter_upwards [equivariant (observed A.closed.1 i) hi q] with y hy
  rw [← view_shift A P,drawLaw,slot_at,slot_at]
  exact hy

end Pythagorean.Codes

