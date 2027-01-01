import Pythagorean.CodeSelect
import Pythagorean.CodeLower
import Pythagorean.CrossInstantiate

/-!
# Measurable lists for the weighted joining

Each list entry is a function of the enlarged base parameter.
A triple is retained precisely when it passes the test for
canonical lines and the exact relation.
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

scoped instance systemMetric (A : System) : MetricSpace A.X := metrizableSpaceMetric A.X

variable (A : System) {P : Ultrafilter Five}

abbrev states (t : Three A.X) (i : Position) := state A (i.view t)

theorem same_data (P : Ultrafilter Five) :
    ∀ᵐ t ∂(A.triple P).law, ∀ᵐ v ∂fibre A P t, fibre A P v = fibre A P t ∧
      states A v = states A t := by
  have hf : ∀ᵐ t ∂(A.triple P).law, ∀ᵐ v ∂fibre A P t, fibre A P v = fibre A P t :=
    known_law (A.Q_le P) fun _ h => mass_meas (A.Q_le P) (sample_meas h)
  have hs (i : Position) : ∀ᵐ t ∂(A.triple P).law, ∀ᵐ v ∂fibre A P t,
      states A v i = states A t i :=
    known_law (A.Q_le P) fun _ h =>
      (mass_meas (μ := A.μ) A.closed.1 (sample_meas h)).comp (slot_meas A P i)
  filter_upwards [hf,ae_all_iff.mpr hs] with t ht hu
  filter_upwards [ht,ae_all_iff.mpr hu] with v hv hw
  exact ⟨hv,funext hw⟩

def Covers (P : Ultrafilter Five) (a : Components.Order) (F : ℕ → Three A.X → Tuple) : Prop :=
  (∀ n, Measurable[A.Q P,inferInstance] (F n)) ∧
    ∀ᵐ y ∂(A.triple P).law, ∀ e, Legal (fibre A P y) (states A y) a e → ∃ n, F n y = e

theorem names_on_joining (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (a : Components.Order) :
    ∃ F, Covers A P a F := by
  let R (j : ℕ) (y : Three A.X) (e : Tuple) :=
    Legal (fibre A P y) (states A y) a e ∧ Near (states A y a.i) j e.1
  have h (j : ℕ) : ∃ g : Three A.X → Tuple, Measurable[A.Q P,inferInstance] g ∧
      ∀ᵐ y ∂(A.triple P).law, ∀ e, R j y e → g y = e := by
    obtain ⟨f,hf,he⟩ := select_ball (ν := fibre A P) (d := states A) (fibre A P).measurable
      (fun i => (state A).measurable.comp (view_meas i)) (regular_fibre A hs hp) a j
    refine lower_selection (r := R j) (A.Q_le P) hf
      (he.mono fun _ hy e hz => hy e hz.1 hz.2) ?_
    filter_upwards [same_data A P] with y hy
    filter_upwards [hy] with v hv e hz
    unfold R
    rw [hv.1,hv.2]
    exact hz
  choose F hF he using h
  refine ⟨F,hF,?_⟩
  filter_upwards [ae_all_iff.mpr he] with y hy e hz
  obtain ⟨j,hj⟩ := ball_exists (states A y a.i) e.1
  exact ⟨j,hy j e ⟨hz,hj⟩⟩

theorem names_cover (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (a : Components.Order)
    {F : ℕ → Three A.X → Tuple} (hF : Covers A P a F) :
    ∀ᵐ y ∂(A.triple P).law, ∀ h : A.X → Circle, ∀ e : Exact (fibre A P y) a h,
      ∃ j, Legal (fibre A P y) (states A y) a (F j y) ∧
        UnitMultiple (vector (states A y a.i) (F j y).1) (circ (states A y a.i) e.meas) := by
  filter_upwards [regular_fibre A hs hp,hF.2] with y hy hz h e
  obtain ⟨t,ht,hu⟩ := legal_of_exact hy e
  obtain ⟨j,hj⟩ := hz t ht
  exact ⟨j,hj.symm ▸ ht,by rw [hj]; exact hu⟩

end Pythagorean.Codes

