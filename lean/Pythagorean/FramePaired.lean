import Pythagorean.FrameRegion
import Pythagorean.FrameTransport

/-!
# Any two members of the cover occur simultaneously in one transport object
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



variable {k ψ} {b : Pattern I k.V}

namespace Book

variable (d : k.Book ψ b)

open Lines

theorem generator_line [Countable I] (p : b.Pins) : ∀ᵐ x ∂A.μ, ∀ i : p.selected,
    UnitMultiple (vector (state A x) (d.f x i.val))
      (circ (state A x) (d.phase_meas p (p.generator i))) := by
  filter_upwards [d.flat_on,d.read_state] with x hx ht i
  have hr : p.embed (FreeAbelianGroup.of i - p.rep (p.generator i)) ∈ b.rel :=
    (p.factor_iff _ _).mp (p.rep_eq (p.generator i)).symm
  obtain ⟨c,hc⟩ := (hx _).mpr hr
  refine (multiple_iff _ _).mpr ⟨c,?_⟩
  filter_upwards [ht,hc] with y hy hz
  unfold read at hz
  rw [map_sub,word_sub,Pi.div_apply] at hz
  have he : p.embed (FreeAbelianGroup.of i) = FreeAbelianGroup.of i.val :=
    FreeAbelianGroup.map_of_apply i
  rw [he,word_of] at hz
  change decode (d.f x i.val) y / d.phase p (p.generator i) y = c
  rw [← hy]
  exact hz

open Pattern

variable {d}

namespace Based

variable (h : d.Based)

theorem paired [Countable I] (j : Bool → I × D) :
    ∃ t : Lines.Transport A, ∀ᵐ x ∂A.μ, ∀ c, x ∈ h.region (j c) → ∃ z : t.A,
      UnitMultiple (vector (state A x) (d.f x (j c).1)) (circ (state A x) (t.line.entry z)) := by
  let p := h.pins j
  obtain ⟨a⟩ := d.bounded p h
  obtain ⟨e,he⟩ := d.adjust p a h
  obtain ⟨t,ht⟩ := transport he h.sparse
  refine ⟨t,?_⟩
  filter_upwards [h.retained j he,e.generator_line p] with x hx hu c hc
  obtain ⟨i,hi⟩ := hx c hc
  obtain ⟨z,hz⟩ := ht (p.generator i)
  refine ⟨z,(multiple_iff _ _).mpr ?_⟩
  rw [hz,← hi]
  exact (multiple_iff _ _).mp (hu i)

end Based

end Book

end Kind
end Pythagorean.Codes

