import Pythagorean.CodeApply

/-!
# Exact-line spanning on almost every conditional triple of the joining
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}
open scoped InnerProductSpace InnerProduct

theorem diagonal_checks [Nonempty A.X] (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (a : Components.Order) {F : ℕ → Three A.X → Tuple} (hF : Covers A P a F) :
    ∀ᵐ y ∂(A.triple P).law, check (fibre A P y) (states A y) a (fun n => F n y)
      (tests (fibre A P) a y) (tests (fibre A P) a y) := by
  have hf (n : ℕ) : Measurable (F n) := (hF.1 n).mono (A.Q_le P) le_rfl
  have hd (i : Position) : Measurable (fun y => states A y i) :=
    (state A).measurable.comp (view_meas i)
  have hi := a.i.marginal (A.triple P)
  have he := slot_same A.closed.1 hi (K := state A)
    (fun _ h => mass_meas A.closed.1 (sample_meas h))
  refine reassemble A.closed.1 hi (self_meas (fibre A P) (d := states A) hd a hf) ?_
  filter_upwards [pair_checks hs hp hc a hF,he,draw A.closed.1 hi (regular_fibre A hs hp)]
    with x hx ht hy
  exact self_of_pair (fibre A P) (μ := state A x) (d := states A) a F hy ht hx

def Total (A : System) (P : Ultrafilter Five) (a : Components.Order) (y : Three A.X) : Prop :=
  ∀ w ∈ tested (fibre A P y) (states A y) a,
    (∀ f : A.X → Circle, ∀ e : Exact (fibre A P y) a f,
      ⟪circ (states A y a.i) e.meas,w⟫_ℂ = 0) → w = 0

theorem active_spanned (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (a : Components.Order) :
    ∀ᵐ y ∂(A.triple P).law, Total A P a y := by
  have hx : ∀ᵐ _ ∂A.μ, True := Eventually.of_forall fun _ => trivial
  letI : Nonempty A.X := ⟨hx.exists.choose⟩
  obtain ⟨F,hF⟩ := names_on_joining A hs hp a
  filter_upwards [regular_fibre A hs hp,diagonal_checks hs hp hc a hF] with y hy hz
  exact fun _ hw h => total_of_scalar hy a (at_field (fibre A P) a y (states A y)) hz hw h

theorem exact_annihilator (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hc : A.Sated P) (a : Components.Order) :
    ∀ᵐ y ∂(A.triple P).law, ∀ w : Space (states A y a.i),
      (∀ f : A.X → Circle, ∀ e : Exact (fibre A P y) a f,
        ⟪circ (states A y a.i) e.meas,w⟫_ℂ = 0) →
      w ∈ (tested (fibre A P y) (states A y) a)ᗮ := by
  filter_upwards [regular_fibre A hs hp,active_spanned hs hp hc a] with y hy hz w hw
  let V := tested (fibre A P y) (states A y) a
  have he : V.starProjection w = 0 := by
    refine hz _ (V.orthogonalProjectionOnto w).property ?_
    intro f e
    rw [← V.inner_starProjection_left_eq_right,V.starProjection_eq_self_iff.mpr
      (Exact.in_active hy e),hw f e]
  simpa only [he,sub_zero] using V.sub_starProjection_mem_orthogonal w

end Pythagorean.Codes

