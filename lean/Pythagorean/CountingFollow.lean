import Pythagorean.CountingGrid
import Pythagorean.CountingPartner
import Pythagorean.CountingLaw

/-!
# A bijection of row matches in a typical square

The column partners of a labelled row define the new row.
The reverse motion is forced by the same column matches.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open Catalogue

def extend (i : Position) (v : Three (Three A.X)) (t : Tuple) : Three Tuple :=
  (k.complete i (left v) (left t),k.complete i (mid v) (mid t),k.complete i (right v) (right t))

theorem extend_column (i l : Position) (v : Three (Three A.X)) (t : Tuple) :
    l.view (k.extend i v t) = k.complete i (l.view v) (l.view t) := by cases l <;> rfl

def follow (i j : Position) (v : Three (Three A.X)) (t : Tuple) : Tuple := row j (k.extend i v t)

theorem follow_meas (i j : Position) : Measurable (Function.uncurry (k.follow i j)) :=
  (row_meas j).comp ((k.completion i measurable_fst.fst measurable_snd.fst).prodMk
    ((k.completion i measurable_fst.snd.fst measurable_snd.snd.fst).prodMk
      (k.completion i measurable_fst.snd.snd measurable_snd.snd.snd)))

theorem follow_cell (i j l : Position) (v : Three (Three A.X)) (t : Tuple) :
    l.view (k.follow i j v t) = k.partner i j (l.view v) (l.view t) := by
  rw [follow,cell,extend_column]
  rfl

structure Square (v : Three (Three A.X)) : Prop where
  rows : ∀ i, k.F.Typical (row i v)
  cols : ∀ l : Position, k.Regular (l.view v)
  laws : ∃ σ, IsProbabilityMeasure σ ∧ SquareLaws A P σ v

theorem tuple_ext {s t : Tuple} (he : ∀ l : Position, l.view s = l.view t) : s = t :=
  Prod.ext (he .first) (Prod.ext (he .second) (he .third))

namespace Square

variable {k : Kind A P} {v : Three (Three A.X)} (s : k.Square v)
    {i : Position} {t : Tuple}
include s

theorem present (ht : k.matched (row i v) t) (l : Position) :
    k.present (i.view (l.view v)) (l.view t) := by
  rw [← cell]
  exact k.matched_view (s.rows i) ht l

theorem filled (ht : k.matched (row i v) t) (l : Position) :
    k.matched (l.view v) (l.view (k.extend i v t)) := by
  rw [extend_column]
  exact ((s.cols l).chosen (i := i) (s.present ht l)).1

theorem self (ht : k.matched (row i v) t) : row i (k.extend i v t) = t := by
  apply tuple_ext
  intro l
  rw [cell,extend_column]
  exact ((s.cols l).chosen (i := i) (s.present ht l)).2

theorem move (ht : k.matched (row i v) t) (j : Position) :
    k.matched (row j v) (k.follow i j v t) := by
  obtain ⟨σ,hσ,hs⟩ := s.laws
  letI : IsProbabilityMeasure σ := hσ
  have he : Ready A P (row i v) (row i (k.extend i v t)) := by rw [s.self ht]; exact ht.1
  refine ⟨complete_row hs (fun l => (s.filled ht l).1) he j,?_⟩
  change k.F.tag (Position.first.view (row j v)) (Position.first.view (row j (k.extend i v t))) = k.τ
  rw [cell,cell]
  exact (k.matched_view (s.cols .first).typical (s.filled ht .first) j).2

theorem back (ht : k.matched (row i v) t) (j : Position) :
    k.follow j i v (k.follow i j v t) = t := by
  apply tuple_ext
  intro l
  rw [follow_cell,follow_cell]
  exact (s.cols l).back (i := i) (s.present ht l) j

end Square

theorem squares (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ d ∂(A.triple P).law, k.F.active k.τ d →
      ∃ h : Good A P d, k.CompatibleLaw (column A P d) ∧ ∀ᵐ v ∂h.matrixLaw, k.Square v := by
  filter_upwards [crossings A hs hp hc,k.column_compatible hs hp hc] with d hd ht he
  obtain ⟨h,hh⟩ := hd
  have h₁ (i : Position) : ∀ᵐ v ∂h.matrixLaw, k.F.Typical (row i v) :=
    ((h.project i).joining P).quasiMeasurePreserving.ae (k.F.typical hs hp hc)
  have h₂ (l : Position) : ∀ᵐ v ∂h.matrixLaw, k.Regular (l.view v) :=
    (l.marginal (h.system.triple P)).quasiMeasurePreserving.ae (ht he).regular
  refine ⟨h,ht he,?_⟩
  filter_upwards [ae_all_iff.mpr h₁,ae_all_iff.mpr h₂,hh] with v hv hu hw
  exact ⟨hv,hu,h.matrixFibre v,inferInstance,hw⟩

end Kind
end Pythagorean.Codes

