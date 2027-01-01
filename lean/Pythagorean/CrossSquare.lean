import Pythagorean.CrossFields
import Pythagorean.CrossBayes

/-!
# A crossing as a single law of nine entries

The columns are the outer coordinates. All assertions refer to
ordinary probabilities on the square, with the full parameter fixed.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory MeasurableSpace Filter Set Relative

variable {X : Type} [m : MeasurableSpace X]

abbrev axis (X : Type) [MeasurableSpace X] (i : Position) :=
  (inferInstance : MeasurableSpace X).comap (i.view (X := X))

abbrev acrossTwo (X : Type) [MeasurableSpace X] (k l : Position) :=
  axis X k ⊔ axis X l

abbrev alongRow (X : Type) [MeasurableSpace X] (i : Position) :=
  (inferInstance : MeasurableSpace (Three X)).comap (row (X := X) i)

theorem view_meas (i : Position) : Measurable (i.view (X := X)) := by
  cases i
  · exact measurable_fst
  · exact measurable_snd.fst
  · exact measurable_snd.snd

theorem row_meas (i : Position) : Measurable (row (X := X) i) :=
  ((view_meas i).comp measurable_fst).prodMk
    (((view_meas i).comp measurable_snd.fst).prodMk ((view_meas i).comp measurable_snd.snd))

theorem axis_le (i : Position) : axis X i ≤ Prod.instMeasurableSpace :=
  (view_meas i).comap_le

theorem across_le (k l : Position) : acrossTwo X k l ≤ Prod.instMeasurableSpace :=
  sup_le (axis_le k) (axis_le l)

theorem cell (i k : Position) (t : Three (Three X)) :
    k.view (row i t) = i.view (k.view t) := by cases k <;> rfl

theorem cell_comap (i k l : Position) :
    (acrossTwo X k l).comap (row (X := X) i) =
      (axis X i).comap k.view ⊔ (axis X i).comap l.view := by
  have he (j : Position) : j.view ∘ row (X := X) i = i.view ∘ j.view := funext (cell i j)
  simp only [acrossTwo,axis,MeasurableSpace.comap_sup,comap_comp,he]

def Pairs (ν : Measure (Three X)) (b : Position → Measure X) : Prop :=
  ∀ i j : Position, i ≠ j →
    MeasurePreserving (fun v => (i.view v,j.view v)) ν ((b i).prod (b j))

variable {μ : Measure (Three (Three X))} {r c : Position → Measure (Three X)}
  {u : Position → Position → Measure X}

structure Crossing (μ : Measure (Three (Three X))) (r c : Position → Measure (Three X))
    (u : Position → Position → Measure X) : Prop where
  row_pairs : ∀ i, Pairs (r i) (u i)
  col_pairs : ∀ k, Pairs (c k) (fun i => u i k)
  rows : ∀ i j : Position, i ≠ j →
    MeasurePreserving (fun t => (row i t,row j t)) μ ((r i).prod (r j))
  cols : Pairs μ c
  row_mp : ∀ i, MeasurePreserving (row i) μ (r i)
  projection : ∀ i k l, PreservesLaw μ (r i) (row i) (acrossTwo (Three X) k l) (acrossTwo X k l)
  extra : ∀ i j, i ≠ j → ∀ k l, PreservesLaw μ (r i) (row i)
    (alongRow X j ⊔ acrossTwo (Three X) k l) (acrossTwo X k l)

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]
  {ν ρ ξ : Measure (Three X)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
  [IsProbabilityMeasure ξ] {i k l : Position}

theorem across (hp : MeasurePreserving (row i) μ ν)
    (hl : PreservesLaw μ ν (row i) (acrossTwo (Three X) k l) (acrossTwo X k l))
    (h : MeasurePreserving (fun t => (k.view t,l.view t)) μ (ρ.prod ξ)) :
    ∀ᵐ t ∂μ, MeasurePreserving (fun y => (k.view y,l.view y))
      (conditional μ (row_meas i).comap_le t)
      ((conditional ρ (axis_le i) (k.view t)).prod (conditional ξ (axis_le i) (l.view t))) :=
  posterior_pair (across_le k l) (across_le k l) (axis_le i) hp hl h
    (Measurable.of_comap_le le_sup_left) (Measurable.of_comap_le le_sup_right) (cell_comap i k l)

theorem Crossing.given_row [∀ i, IsProbabilityMeasure (r i)] [∀ k, IsProbabilityMeasure (c k)]
    (h : Crossing μ r c u) (i : Position) (hkl : k ≠ l) :
    ∀ᵐ t ∂μ, MeasurePreserving (fun y => (k.view y,l.view y))
      (conditional μ (row_meas i).comap_le t)
      ((conditional (c k) (axis_le i) (k.view t)).prod (conditional (c l) (axis_le i) (l.view t))) :=
  across (h.row_mp i) (h.projection i k l) (h.cols k l hkl)

end Pythagorean.Components

