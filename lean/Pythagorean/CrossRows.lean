import Pythagorean.CrossFields
import Pythagorean.CrossProduct
import Pythagorean.CrossIndependence

/-!
# Two rows and two columns over the full square parameter
-/

noncomputable section

namespace Pythagorean.Components

open Filter MeasureTheory ProbabilityTheory Relative Sating Successive

variable {A : System} {P : Ultrafilter Five} {x : Three A.X}

theorem coordinates (A : System) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    {i j : Position} (hij : i ≠ j) :
    ∀ᵐ y ∂(A.triple P).law, MeasurePreserving (fun t => (i.view t,j.view t))
      (fibre A P y) ((conditional A.μ A.closed.1 (i.view y)).prod
        (conditional A.μ A.closed.1 (j.view y))) :=
  product_over_base (A.Q_le P) A.closed.1 A.closed.1 (i.marginal _) (j.marginal _)
    (slot_meas _ _ _) (slot_meas _ _ _) ((A.lim P).coordinate_enlarged hp hs A.closed hij)
    (((A.lim P).coordinate_enlarged hp hs A.closed hij.symm).restrict_base (base_le _ _ _))

namespace Good

variable (h : Good A P x)

abbrev matrixFibre := fibre h.system P

theorem rows (hs : Cube.Structure) (hsat : A.Sated P) {i j : Position} (hij : i ≠ j) :
    ∀ᵐ y ∂h.matrixLaw, MeasurePreserving (fun t => (row i t,row j t))
      (h.matrixFibre y) ((fibre A P (row i y)).prod (fibre A P (row j y))) :=
  product_over_base (h.system.Q_le P) (A.Q_le P) (A.Q_le P)
    ((h.project i).joining P) ((h.project j).joining P)
    ((h.project i).enlarged P) ((h.project j).enlarged P)
    (h.row_law hs hsat hij) (hsat.law (h.project j) none)

theorem columns (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    {i j : Position} (hij : i ≠ j) :
    ∀ᵐ y ∂h.matrixLaw, MeasurePreserving (fun t => (i.view t,j.view t))
      (h.matrixFibre y) ((conditional h.system.μ h.system.closed.1 (i.view y)).prod
        (conditional h.system.μ h.system.closed.1 (j.view y))) :=
  coordinates h.system hs hp hij

theorem first_columns (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    MeasurePreserving (fun t => (left t,mid t)) h.matrixLaw (h.system.μ.prod h.system.μ) :=
  first_two (h.system.lim P) hp hs h.erg

end Good
end Pythagorean.Components

