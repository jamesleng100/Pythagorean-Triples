import Pythagorean.ShiftConfig
import Pythagorean.RemovalTheorem

/-!
# Passing positivity from the zero-shift law to independent directions
-/

noncomputable section

namespace Pythagorean.Faces.Shift

open Removal Filter MeasureTheory Concentration
open scoped Classical Topology

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] {M C : ℕ}
    {P : Ultrafilter ℕ} {μ ν : Measure (Ultrafilter (Point I J T))}
    {F : T → Tuple J →+ Tuple I} {A : Set (Sample I)}

theorem tie_positive (hν : Law P (tie F C) ν) {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ n in (P : Filter ℕ), ε ≤ occurrence (C+1) A n) :
    0 < ν.real (stone (⋂ q, accepts F A q)) := by
  apply lt_of_lt_of_le he
  apply ge_of_tendsto (hν _)
  filter_upwards [h] with n hn
  simp only [tie_event]
  rw [avg_first (Y := T → Small J T n) (fun x : Box I (C+1) n => flag ((n,x.val) ∈ A))]
  exact hn

theorem law_reindex {X : Type} {Z : ℕ → Type} {e e' : ∀ n, Fintype (Z n)}
    {i : ∀ n, Z n → X} {ρ : Measure (Ultrafilter X)} (h : @Law X Z e P i ρ) :
    @Law X Z e' P i ρ := by
  rwa [Subsingleton.elim e' e]

set_option maxHeartbeats 500000 in
theorem draw_positive [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Fits C M F) (hμ : Law P (draw M) μ) (hν : Law P (tie F C) ν)
    (hv : 0 < ν.real (stone (⋂ q, accepts F A q))) :
    0 < μ.real (stone (⋂ q, accepts F A q)) := by
  let b := fun (n : ℕ) (v : Box I (M+1) n) => v.val
  let z := fun (n : ℕ) (v : Big J T n) => v.val
  have h : Law P (productPoint (J := Option T) b z) μ := hμ
  have hd (q : Option T) (U : Set (Point I J T)) (hu : Uses (exceptAt q) U) :
      ν.real (stone U) ≤ marginalCost I J T M * μ.real (stone U) :=
    le_of_tendsto_of_tendsto' (hν U) ((hμ U).const_mul (marginalCost I J T M))
      (fun n => compare_marginal hf n q hu)
  refine product_transfer (I := Option T) (J := Option T) (B := Tuple I) (Z := Tuple J)
    (X := Box I (M+1)) (Y := Big J T) (b := b) (z := z) (μ := μ) (ν := ν) (P := P)
    (T := exceptAt) (E := accepts F A) ?_ (marginal_cost_pos I J T M) hd (ignores F A) hv
  exact law_reindex h

theorem config_dense (hp : (P : Filter ℕ) ≤ atTop) (hμ : Law P (draw M) μ)
    (hv : 0 < μ.real (stone (⋂ q, accepts F (clipped C A) q))) :
    ¬ Thin (C+1) (shifts F A) := by
  intro ht
  have hh := ((thin_frequency (Nat.succ_pos C) ht).mono_left hp).const_mul (configCost I J T C)
  rw [mul_zero] at hh
  exact hv.not_ge (le_of_tendsto_of_tendsto' (hμ _) hh (compare_config F A M C))

end Pythagorean.Faces.Shift

