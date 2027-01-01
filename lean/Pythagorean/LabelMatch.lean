import Pythagorean.LabelShift
import Pythagorean.CountingFollow

/-!
# Moving all three entries of a match by the same time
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


open Catalogue

def moving (q : D) (y : Three A.X) (t : Tuple) : Tuple :=
  (k.advance q y.1 t.1,k.advance q y.2.1 t.2.1,k.advance q y.2.2 t.2.2)

theorem moving_view (q : D) (y : Three A.X) (t : Tuple) (l : Position) :
    l.view (k.moving q y t) = k.advance q (l.view y) (l.view t) := by cases l <;> rfl

theorem moving_meas (q : D) : Measurable (Function.uncurry (k.moving q)) :=
  (k.advance_meas q (measurable_fst.fst.mono le_rfl A.closed.1) measurable_snd.fst).prodMk
    ((k.advance_meas q (measurable_fst.snd.fst.mono le_rfl A.closed.1) measurable_snd.snd.fst).prodMk
      (k.advance_meas q (measurable_fst.snd.snd.mono le_rfl A.closed.1) measurable_snd.snd.snd))

variable {k} {y : Three A.X} {t : Tuple}

theorem matched_advance (hy : k.Regular y)
    (hm : MeasurePreserving (shift A P q) (fibre A P y) (fibre A P (shift A P q y)))
    (ha : ∀ l : Position, k.Advance q (l.view y)) (ht : k.matched y t) :
    k.matched (shift A P q y) (k.moving q y t) := by
  have h (l : Position) : k.present (A.T.T q (l.view y)) (l.view (k.moving q y t)) ∧
      Moved A q (l.view y) (l.view t) (l.view (k.moving q y t)) := by
    rw [moving_view]
    exact (ha l).moves _ (k.matched_view hy.typical ht l)
  have hv (l : Position) :
      Valid (states A (shift A P q y) l) (l.view (k.moving q y t)) := by
    unfold states
    rw [view_shift]
    exact (ha l).target _ (h l).1
  refine ⟨⟨hv .first,hv .second,hv .third,decode_single _,decode_single _,decode_single _,?_⟩,
    (h .first).1.2⟩
  obtain ⟨r,hr⟩ := Ready.flat ht.1
  have hh (l : Position) : ∃ z, ∀ᵐ w ∂fibre A P y,
      decode (l.view (k.moving q y t)) (l.view (shift A P q w)) =
        z * decode (l.view t) (l.view w) := by
    obtain ⟨z,hz⟩ := (h l).2
    refine ⟨z,?_⟩
    filter_upwards [(hy.pairs.marginal l).quasiMeasurePreserving.ae hz] with w hw
    rw [view_shift]
    exact (div_eq_iff_eq_mul).mp hw
  choose z hz using hh
  refine ⟨z .first * z .second * z .third * r,transfer_ae hm ?_⟩
  filter_upwards [hz .first,hz .second,hz .third,hr] with w h₁ h₂ h₃ hw
  change decode (Position.first.view (k.moving q y t)) (Position.first.view (shift A P q w)) *
    decode (Position.second.view (k.moving q y t)) (Position.second.view (shift A P q w)) *
    decode (Position.third.view (k.moving q y t)) (Position.third.view (shift A P q w)) = _
  rw [h₁,h₂,h₃,← hw]
  simp only [rowProduct,productAt,Components.Order.natural,Position.view,left,mid,right]
  ac_rfl

theorem moving_corresponds (hy : k.Regular y) (hz : k.Regular (shift A P q y))
    (hm : MeasurePreserving (shift A P q) (fibre A P y) (fibre A P (shift A P q y)))
    (ha : ∀ l : Position, k.Advance q (l.view y))
    (hb : k.Advance q⁻¹ (A.T.T q (left y))) :
    Enumeration.Corresponds k.tuples k.tuples y (shift A P q y) (k.moving q y) := by
  have ht (s : Tuple) (hs : k.matched y s) := matched_advance hy hm ha hs
  constructor
  · exact ht
  · intro u v hu hv he
    apply Legal.eq_of_view hy.pairs hu.1 hv.1 (i := .first)
    exact ((ha .first).corresponds hb).inj _ _ (k.matched_view hy.typical hu .first)
      (k.matched_view hy.typical hv .first) (congrArg Prod.fst he)
  intro u hu
  have h₁ := k.matched_view hz.typical hu .first
  rw [view_shift] at h₁
  obtain ⟨c,hc,he⟩ := ((ha .first).corresponds hb).onto _ h₁
  obtain ⟨s,hs,hh⟩ := hy.fill .first hc
  refine ⟨s,hs,Legal.eq_of_view hz.pairs (ht s hs).1 hu.1 (i := .first) ?_⟩
  rw [moving_view,hh]
  exact he

end Kind
end Pythagorean.Codes

