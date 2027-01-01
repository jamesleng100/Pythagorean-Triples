import Pythagorean.ExtractPiece
import Pythagorean.CrossExact

/-!
# A conditional Fourier coefficient depends only on the line up to a unit scalar
-/

noncomputable section

namespace Pythagorean.Extraction

open MeasureTheory Filter Set Components Cross Lines
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable {X I : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {hu : U ≤ m}

variable [StandardBorelSpace X]

namespace Piece

variable (s t : Piece μ hu) (w : Space μ)

abbrev line (x : X) := circ (conditional μ hu x) s.meas

theorem coef_transfer {x : X} (h : UnitMultiple (s.line x) (t.line x))
    (hz : t.coef w x = 0) : s.coef w x = 0 := by
  obtain ⟨c,hc⟩ := (multiple_iff _ _).mp h
  have he : s.coef w x = conj (c:ℂ) * t.coef w x := by
    unfold coef
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hc] with y hy
    unfold integrand
    rw [div_eq_iff_eq_mul.mp hy,Circle.coe_mul,map_mul,mul_assoc]
  rw [he,hz,mul_zero]

theorem coef_vec :
    ∀ᵐ x ∂μ, (x ∈ t.S → s.coef t.vec x = ⟪s.line x,t.line x⟫_ℂ) ∧
      (x ∉ t.S → s.coef t.vec x = 0) := by
  filter_upwards [passes hu t.vec_ae,known_event (μ := μ) hu t.known] with x hx ht
  constructor
  · intro h
    rw [coef,line,line,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx,ht,circ_apply (μ := conditional μ hu x) s.meas,
      circ_apply (μ := conditional μ hu x) t.meas] with y hy he hs hv
    rw [RCLike.inner_apply',hs,hv,integrand,hy,value,indicator_of_mem (he.mpr h)]
  intro h
  apply integral_eq_zero_of_ae
  filter_upwards [hx,ht] with y hy he
  rw [integrand,hy,value,indicator_of_notMem (mt he.mp h),mul_zero]
  rfl

theorem orthogonal
    (h : ∀ᵐ x ∂μ, x ∈ s.S → x ∈ t.S → ⟪s.line x,t.line x⟫_ℂ = 0) :
    ⟪s.vec,t.vec⟫_ℂ = 0 := by
  apply s.inner_zero
  filter_upwards [s.coef_vec t,h] with x hx ht hs
  by_cases hh : x ∈ t.S
  · exact (hx.1 hh).trans (ht hs hh)
  exact hx.2 hh

theorem visible_meas : MeasurableSet[U] {x | s.coef w x ≠ 0} :=
  (measurableSet_eq_fun (s.coef_meas w) measurable_const).compl

def retain : Piece μ hu := s.cut _ (s.visible_meas w)

def discard : Piece μ hu := s.cut _ (s.visible_meas w).compl

end Piece

end Pythagorean.Extraction

