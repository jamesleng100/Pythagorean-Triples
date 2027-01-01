import Pythagorean.SquareExpansion
import Pythagorean.LawApproximation

/-!
# Quantizing a finite list of base coefficients
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open MeasureTheory Filter Set

theorem discretize {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ (s : Finset ℤ) (a : s → ℝ) (b : ℝ → s), Measurable b ∧
      ∀ x, |x| ≤ C → |x - a (b x)| ≤ ε := by
  let lo := ⌊-C / ε⌋
  let hi := ⌊C / ε⌋
  let s := Finset.Icc lo hi
  have hl : lo ≤ hi :=
    Int.floor_mono (div_le_div_of_nonneg_right (neg_le_self hc) he.le)
  let clamp : ℤ → s := fun j => if h : j ∈ s then ⟨j,h⟩ else ⟨lo,Finset.mem_Icc.mpr ⟨le_rfl,hl⟩⟩
  refine ⟨s,fun j => (j.val:ℝ) * ε,fun x => clamp ⌊x / ε⌋,
    (measurable_of_countable clamp).comp (measurable_id.div_const ε).floor,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hm : ⌊x / ε⌋ ∈ s := Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right h₁ he.le),
      Int.floor_mono (div_le_div_of_nonneg_right h₂ he.le)⟩
  simp only [clamp,dif_pos hm]
  have ht := (le_div_iff₀ he).mp (Int.floor_le (x / ε))
  have hu := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (x / ε))
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] (T : Action μ)
  (b : Test μ) (w : Weights) (r : Param → D)

theorem select_coefficients {ε : ℝ} (he : 0 < ε) :
    ∃ (I : Type) (_ : Finite I) (v : I → X → ℝ) (j : D → X → I),
      (∀ i, Measurable (v i)) ∧ (∀ q i, MeasurableSet[U] {x | j q x = i}) ∧
      ∀ q, ∀ᵐ x ∂μ, |expansion T U b w r q x - v (j q x) x| ≤ ε := by
  classical
  let C := b.bound
  have hc : 0 < C := b.positive
  obtain ⟨s,a,k,hk,hk'⟩ := discretize (mul_nonneg hc.le hc.le) (div_pos he hc)
  let I := (p : w.shapes) → s
  let d (q : D) (p : Param) := coeff μ U (b.act T (r p)).v (b.act T q).v
  let j : D → X → I := fun q x p => k (d q p x)
  let val (i : I) (p : Param) := if h : p ∈ w.shapes then a (i ⟨p,h⟩) else 0
  let v := fun i x => w.mean fun p => (b.act T (r p)).v x * val i p
  refine ⟨I,inferInstance,v,j,?_,?_,?_⟩
  · intro i
    unfold v Weights.mean
    exact Finset.measurable_fun_sum _ fun p _ => measurable_const.mul
      ((Lp.stronglyMeasurable _).measurable.mul measurable_const)
  · intro q i
    have hg (p : w.shapes) : Measurable[U,inferInstance] (d q p) :=
      stronglyMeasurable_condExp.measurable
    letI : MeasurableSpace X := U
    have hj : Measurable (j q) := measurable_pi_lambda _ fun p => hk.comp (hg p)
    exact hj (measurableSet_singleton i)
  intro q
  have hh (p : w.shapes) : ∀ᵐ x ∂μ, |(b.act T (r p)).v x| ≤ C ∧ |d q p x| ≤ C*C :=
    (b.act T (r p)).bounded.and (coeff_bound U (b.act T (r p)) (b.act T q))
  filter_upwards [ae_all_iff.mpr hh] with x hx
  unfold expansion v
  rw [← Weights.mean_sub]
  refine (w.abs_mean _).trans ?_
  rw [← w.mean_const ε]
  unfold Weights.mean
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have h₁ := hx ⟨p,hp⟩
  simp only [val,dif_pos hp,j,← mul_sub,abs_mul]
  exact (mul_le_mul h₁.1 (hk' _ h₁.2) (abs_nonneg _) hc.le).trans_eq
    (mul_div_cancel₀ ε hc.ne')

end Pythagorean.RelativeSquare

