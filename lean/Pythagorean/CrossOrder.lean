import Pythagorean.CrossSquare
import Pythagorean.CrossAround

/-!
# Reading the four surrounding variables in an arbitrary order
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory MeasurableSpace Relative Set

variable {X : Type} [m : MeasurableSpace X]
  {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}
  [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (r i)]
  [∀ k, IsProbabilityMeasure (c k)] [∀ i k, IsProbabilityMeasure (u i k)]

structure Order where
  i : Position
  j : Position
  k : Position
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Order

def swap (a : Order) : Order := ⟨a.i,a.k,a.j,a.ik,a.ij,a.jk.symm⟩

def turn (a : Order) : Order := ⟨a.j,a.k,a.i,a.jk,a.ij.symm,a.ik.symm⟩

def first (a : Order) : Order := ⟨a.j,a.i,a.k,a.ij.symm,a.jk,a.ik⟩

def natural : Order := ⟨.first,.second,.third,by decide,by decide,by decide⟩

end Order

abbrev entry (i k : Position) (t : Three (Three X)) := i.view (k.view t)

theorem entry_row (i k : Position) :
    entry (X := X) i k = k.view ∘ row i := (funext (cell i k)).symm

theorem entry_meas (i k : Position) : Measurable (entry (X := X) i k) :=
  (view_meas _).comp (view_meas _)

theorem Pairs.marginal {ν : Measure (Three X)} {v : Position → Measure X}
    [∀ i, IsProbabilityMeasure (v i)] (h : Pairs ν v) (i : Position) :
    MeasurePreserving i.view ν (v i) := by
  obtain ⟨j,hj⟩ : ∃ j : Position, i ≠ j := by
    cases i
    · exact ⟨.second,by decide⟩
    · exact ⟨.first,by decide⟩
    · exact ⟨.first,by decide⟩
  exact measurePreserving_fst.comp (h i j hj)

namespace Crossing

variable (s : Crossing μ r c u)
include s

theorem col_mp (k : Position) : MeasurePreserving k.view μ (c k) :=
  s.cols.marginal k

theorem from_rows (a b : Order) :
    Cross.Triple μ (u a.j b.i) (u a.i b.j) (u a.i b.k)
      (entry a.j b.i) (entry a.i b.j) (entry a.i b.k) := by
  rw [entry_row,entry_row a.i b.j,entry_row a.i b.k]
  exact (((s.row_pairs a.j).marginal b.i).prod ((s.row_pairs a.i) b.j b.k b.jk)).comp
    (s.rows a.j a.i a.ij.symm)

theorem from_columns (a b : Order) :
    Cross.Triple μ (u a.i b.j) (u a.j b.i) (u a.k b.i)
      (entry a.i b.j) (entry a.j b.i) (entry a.k b.i) :=
  (((s.col_pairs b.j).marginal a.i).prod ((s.col_pairs b.i) a.j a.k a.jk)).comp
    (s.cols b.j b.i b.ij.symm)

theorem surrounding (a b : Order) :
    Cross.Around μ (u a.j b.i) (u a.k b.i) (u a.i b.j) (u a.i b.k)
      (entry a.j b.i) (entry a.k b.i) (entry a.i b.j) (entry a.i b.k) :=
  ⟨s.from_rows a b,s.from_rows a.swap b,s.from_columns a b,s.from_columns a b.swap⟩

end Crossing
end Pythagorean.Components

