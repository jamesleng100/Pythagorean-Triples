import Pythagorean.LabelRigid
import Pythagorean.FrameRecord
import Pythagorean.FrameDistances

/-!
# A frame records every label and preserves integer relations and distances
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Relations Frames

variable {I : Type} (ψ : Space A → k.V)


def linesOf (A : System) (f : I → Name) : I → A.X → Circle := fun i => decode (f i)

def values (x : A.X) (f : I → Name) (i : I) := ψ (⟨x⟩,f i)

structure Chart (b : Pattern I k.V) (x : A.X) (f : I → Name) : Prop where
  into : ∀ i, k.present x (f i)
  inj : Function.Injective f
  onto : ∀ c, k.present x c → ∃ i, f i = c
  relation : Relations.kernel (state A x) (linesOf A f) = b.rel
  distances : b.Fits (k.values ψ x f)

def origin (U : D →* (k.V ≃ᵢ k.V)) (x : A.X) : Pattern (k.Labels x) k.V where
  U := U
  v := k.attached ψ x
  rel := Relations.kernel (state A x) (linesOf A (Subtype.val (p := k.present x)))

theorem chart_pattern (U : D →* (k.V ≃ᵢ k.V)) (x : A.X) :
    k.Chart ψ (k.origin ψ U x) x Subtype.val :=
  ⟨fun i => i.property,Subtype.val_injective,fun c hc => ⟨⟨c,hc⟩,rfl⟩,rfl,fun _ _ _ _ => rfl⟩

variable {k} {y : Three A.X}

def via (k : Kind A P) (y : Three A.X) (j : Position) (i : k.Labels (left y)) :=
  k.partner .first j y i.val

theorem Regular.partners (h : k.Regular y) (i : k.Labels (left y)) :
    Match (fibre A P y) Components.Order.natural
      (decode i.val) (decode (k.via y .second i)) (decode (k.via y .third i)) := by
  obtain ⟨ht,he⟩ := h.chosen (i := .first) (c := i.val) i.property
  have hh := ht.1.matched
  change (k.complete .first y i.val).1 = i.val at he
  rw [he] at hh
  exact hh

theorem Regular.orthogonal (h : k.Regular y) :
    Relations.Pure (state A (left y)) (linesOf A (Subtype.val (p := k.present (left y)))) :=
  pure_of_matches (a := Components.Order.natural) (g := linesOf A (k.via y .second))
    (h := linesOf A (k.via y .third)) h.pairs h.partners

end Kind
end Pythagorean.Codes

