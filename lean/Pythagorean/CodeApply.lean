import Pythagorean.CodeSelf
import Pythagorean.CodeSample

/-!
# Two independent draws at the base of the joining pass the scalar tests
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}
variable [Nonempty A.X]

theorem on_row (i : Position) (t : Three (Three A.X)) :
    states A (row i t) = fun k => state A (i.view (k.view t)) := by
  funext k
  unfold states
  rw [cell]

theorem Meet.check {a : Components.Order} {y z : Three A.X}
    (h : Meet A P a.i a.i y z) {F : ℕ → Tuple}
    (hF : ∀ t, Legal (fibre A P y) (states A y) a t → ∃ n, F n = t) :
    Codes.check (fibre A P y) (states A y) a F (tests (fibre A P) a y) (tests (fibre A P) a z) := by
  have hr : Reps (fibre A P y) (states A y) a (tests (fibre A P) a y) :=
    at_field (fibre A P) a y (states A y)
  obtain ⟨t,σ,hσ,hs,h₁,h₂,rfl⟩ := h
  letI : IsProbabilityMeasure σ := hσ
  rw [h₁,h₂,on_row] at hr hF ⊢
  exact at_square hs a a hF hr (at_field (fibre A P) a _ _)

theorem pair_checks (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (a : Components.Order) {F : ℕ → Three A.X → Tuple} (hF : Covers A P a F) :
    ∀ᵐ x ∂A.μ, ∀ᵐ y ∂drawLaw A P a.i x, ∀ᵐ z ∂drawLaw A P a.i x,
      check (fibre A P y) (states A y) a (fun n => F n y) (tests (fibre A P) a y)
        (tests (fibre A P) a z) := by
  have hf (n : ℕ) : Measurable (F n) := (hF.1 n).mono (A.Q_le P) le_rfl
  have hd (i : Position) : Measurable (fun y => states A y i) :=
    (state A).measurable.comp (view_meas i)
  refine crossing_test hs hp hc a.i a.i
    (two_meas (fibre A P) (d := states A) hd a hf) ?_
  filter_upwards [hF.2] with y hy z hz
  exact hz.check hy

end Pythagorean.Codes

