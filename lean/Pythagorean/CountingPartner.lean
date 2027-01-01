import Pythagorean.CountingMatches
import Pythagorean.CountingChoose

/-!
# Measurable completion of a match, specified by any one label
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


def found (i : Position) (y : Three A.X) (c : Name) (n : ℕ) : Prop :=
  k.matched y (k.tuples.read n y) ∧ i.view (k.tuples.read n y) = c

def complete (i : Position) (y : Three A.X) (c : Name) : Tuple :=
  Enumeration.select (fun n => k.tuples.read n y) (k.found i y c)

theorem complete_meas {Y : Type} [n : MeasurableSpace Y] {u : Y → Three A.X} {c : Y → Name}
    (i : Position) (hu : Measurable[n,A.Q P] u) (hc : Measurable c) :
    Measurable (fun v => k.complete i (u v) (c v)) := by
  have hm (m : ℕ) : Measurable (fun v => k.tuples.read m (u v)) :=
    ((k.F.covers Components.Order.natural).1 m).comp hu
  exact Enumeration.select_meas (p := fun v => k.found i (u v) (c v)) hm fun m =>
    (k.match_meas hu (hm m)).inter (measurableSet_eq_fun ((view_meas i).comp (hm m)) hc)

theorem completion {Y : Type} [MeasurableSpace Y] {u : Y → Three A.X} {c : Y → Name}
    (i : Position) (hu : Measurable u) (hc : Measurable c) :
    Measurable (fun v => k.complete i (u v) (c v)) :=
  k.complete_meas i (hu.mono le_rfl (A.Q_le P)) hc

theorem Regular.chosen {k : Kind A P} {y : Three A.X} (h : k.Regular y)
    {i : Position} {c : Name} (hc : k.present (i.view y) c) :
    k.matched y (k.complete i y c) ∧ i.view (k.complete i y c) = c := by
  obtain ⟨t,ht,he⟩ := h.fill i hc
  obtain ⟨n,hn⟩ := h.complete t ht
  have hz : k.found i y c n := by
    unfold found
    rw [hn]
    exact ⟨ht,he⟩
  exact Enumeration.firstHit_spec (p := k.found i y c) ⟨n,hz⟩

theorem Regular.returns {k : Kind A P} {y : Three A.X} (h : k.Regular y)
    {t : Tuple} (ht : k.matched y t) (i : Position) :
    k.complete i y (i.view t) = t := by
  have hv := h.chosen (i := i) (k.matched_view h.typical ht i)
  exact Legal.eq_of_view h.pairs hv.1.1 ht.1 hv.2

def partner (i j : Position) (y : Three A.X) (c : Name) := j.view (k.complete i y c)

theorem partner_meas {Y : Type} [MeasurableSpace Y] {u : Y → Three A.X} {c : Y → Name}
    (i j : Position) (hu : Measurable u) (hc : Measurable c) :
    Measurable (fun v => k.partner i j (u v) (c v)) :=
  (view_meas j).comp (k.completion i hu hc)

theorem Regular.back {k : Kind A P} {y : Three A.X} (h : k.Regular y)
    {i : Position} {c : Name} (hc : k.present (i.view y) c) (j : Position) :
    k.partner j i y (k.partner i j y c) = c := by
  obtain ⟨ht,he⟩ := h.chosen (i := i) hc
  unfold partner
  rw [h.returns ht]
  exact he

end Kind
end Pythagorean.Codes

