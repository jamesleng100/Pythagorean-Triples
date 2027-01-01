import Pythagorean.CountingNames
import Pythagorean.CountingChoose
import Pythagorean.CodeEquivariant

/-!
# A measurable forward time map on the counted labels
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)

open Lines

variable {q : D} {x : A.X} {c e : Name}


def wants (q : D) (x : A.X) (c : Name) (n : ℕ) : Prop :=
  k.present (A.T.T q x) (k.L n (A.T.T q x)) ∧ Moved A q x c (k.L n (A.T.T q x))

def advance (q : D) (x : A.X) (c : Name) :=
  Enumeration.select (fun n => k.L n (A.T.T q x)) (k.wants q x c)

theorem advance_meas {Y : Type} [m : MeasurableSpace Y] {u : Y → A.X} {v : Y → Name}
    (q : D) (hu : Measurable[m,A.U] u) (hv : Measurable v) :
    Measurable (fun y => k.advance q (u y) (v y)) := by
  have ht : Measurable[m,A.U] (fun y => A.T.T q (u y)) :=
    (show Measurable[A.U,A.U] (A.T.T q) from A.closed.2.1 q).comp hu
  have hr (n : ℕ) := (k.lists.1 n).comp ht
  refine Enumeration.select_meas (p := fun y => k.wants q (u y) (v y)) hr ?_
  intro n
  refine (k.F.layer_base k.τ ht (hr n)).inter ?_
  refine flat_meas (ν := fun y => state A (u y)) ((state_base A).comp hu)
    (f := fun y w => decode (k.L n (A.T.T q (u y))) (A.T.T q w) / decode (v y) w) ?_
  exact (compose_two (decode (X := A.X)) (decode_meas A.X) ((hr n).comp measurable_fst)
    ((A.T.preserves q).measurable.comp measurable_snd)).div
      (compose_two (decode (X := A.X)) (decode_meas A.X) (hv.comp measurable_fst) measurable_snd)

structure Advance (q : D) (x : A.X) : Prop where
  state_map : MeasurePreserving (A.T.T q) (state A x) (state A (A.T.T q x))
  valid : ∀ c, k.present x c → Valid (state A x) c
  target : ∀ e, k.present (A.T.T q x) e → Valid (state A (A.T.T q x)) e
  moves : ∀ c, k.present x c → k.present (A.T.T q x) (k.advance q x c) ∧
    Moved A q x c (k.advance q x c)

theorem advances (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (q : D) : ∀ᵐ x ∂A.μ, k.Advance q x := by
  have mp := (A.T.preserves q).quasiMeasurePreserving
  filter_upwards [move_state A q,k.F.common_valid,mp.ae k.F.common_valid,mp.ae k.lists.2,
    k.F.moves_preserve_tags hs hp hc q] with x hx hu hv hl ht
  refine ⟨hx,fun _ h => hu _ h.1,fun _ h => hv _ h.1,?_⟩
  intro c hc'
  obtain ⟨e,he,hm⟩ := move_exists hx c
  obtain ⟨hh,hτ⟩ := ht c e hc'.1 he hm
  obtain ⟨n,hn⟩ := hl e hh
  have hh' : k.wants q x c n := by
    unfold wants
    rw [hn]
    exact ⟨⟨hh,hτ.symm.trans hc'.2⟩,hm⟩
  exact Enumeration.firstHit_spec (p := k.wants q x c) ⟨n,hh'⟩

namespace Advance

variable {k} (h : k.Advance q x)

include h

theorem left_inverse (h' : k.Advance q⁻¹ (A.T.T q x)) (hc : k.present x c) :
    k.advance q⁻¹ (A.T.T q x) (k.advance q x c) = c := by
  obtain ⟨he,hm⟩ := h.moves c hc
  obtain ⟨hf,ht⟩ := h'.moves _ he
  exact ht.unique (hm.symm h.state_map) h'.state_map (h'.target _ hf)
    (by rw [← A.T.mul,inv_mul_cancel,A.T.one]; exact h.valid c hc)

end Advance
end Kind
end Pythagorean.Codes

