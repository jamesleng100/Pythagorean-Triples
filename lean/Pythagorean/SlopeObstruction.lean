import Pythagorean.FieldSlopes
import Pythagorean.StrictPowers

/-!
# A uniform bound for the reverse determination is impossible

Only a strict inequality between two fields of powers is needed here.
This is a qualitative form of the Frobenius slopes lemma.
-/

noncomputable section

namespace Pythagorean.Faces.AxisSystem

variable {E : Type} [Field E] [IsAlgClosed E] {k : Subfield E} [IsAlgClosed k]
    {p C : ℕ} [Fact p.Prime] [CharP E p] (d : AxisSystem k p C)
    {u : Axis} {n m M j : ℕ}

theorem frobenius_obstruction (hu : u ≠ 0) (hn : 0 < n) (hp : ¬ p ∣ n)
    (hm : 0 < m) (hM : p^M ∣ m)
    (hr : (geom k).eRk (d.Z u) ≤ (geom k).eRk (d.Z (n • u)))
    (ht : 0 < (geom k).eRk (d.Z u)) (hj : C+C+j < M) :
    ¬ Delay p j (hull k (d.Z (m • u))) (d.Z (n • u)) := by
  intro h
  have hh : powered p j (d.B (n • u)) ≤ d.B (m • u) := h.powered base_le_hull
  have he := d.valuation_bound hu hn hp hm hM hr
  apply strict_powers (p := p) (d.finite _) (ht.trans_le hr) hj
  rw [powered_add]
  exact (powered_mono hh).trans he

theorem degree_obstruction (hu : u ≠ 0) (hn : 0 < n) (hp : ¬ p ∣ n)
    (hm : 0 < m) (hM : p^M ∣ m)
    (hr : (geom k).eRk (d.Z u) ≤ (geom k).eRk (d.Z (n • u)))
    (ht : 0 < (geom k).eRk (d.Z u)) (hj : C+C+j < M) :
    ∃ x ∈ d.Z (n • u), ¬ Bounded (hull k (d.Z (m • u))) x j := by
  by_contra! h
  exact d.frobenius_obstruction hu hn hp hm hM hr ht hj (Delay.of_bounded h)

end Pythagorean.Faces.AxisSystem

