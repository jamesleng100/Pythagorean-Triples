import Pythagorean.FixedSpace
import Pythagorean.Koopman

/-!
# Positive parts of fixed functions
-/

noncomputable section

namespace Pythagorean.Spectrum.Unitary

open MeasureTheory Filter Set
open scoped Topology

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} {S : Action μ}
  {u : ι → Weights} {F : Filter ι} {r : Param → D}
  {v g : Lp ℝ 2 μ}

theorem displacement_posPart (S : Action μ) (q : D) (v : Lp ℝ 2 μ) :
    ‖S.koopman.T q (Lp.posPart v) - Lp.posPart v‖ ≤ ‖S.koopman.T q v - v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (S.koopman.T q (Lp.posPart v)) (Lp.posPart v),
    Lp.coeFn_sub (S.koopman.T q v) v,S.koopman_apply q v,S.koopman_apply q (Lp.posPart v),
    Lp.coeFn_posPart v,(S.preserves q).quasiMeasurePreserving.ae (Lp.coeFn_posPart v)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,h₂,Pi.sub_apply,h₃,h₄,Function.comp_apply,h₅,h₆,Real.norm_eq_abs]
  generalize v (S.T q x) = a
  generalize v x = b
  rw [abs_le]
  have h₁ := le_abs_self (a-b)
  have h₂ := neg_le_abs (a-b)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [max_eq_left,max_eq_right,ha,hb] <;> constructor <;> linarith

theorem Fixed.posPart (hv : S.koopman.Fixed u F r v) :
    S.koopman.Fixed u F r (Lp.posPart v) := by
  rw [fixed_iff_energy] at *
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv ?_ ?_
  · intro i
    exact le_trans (le_of_eq ((u i).mean_const 0).symm) ((u i).mean_mono fun p => sq_nonneg _)
  · intro i
    exact (u i).mean_mono fun p => pow_le_pow_left₀ (norm_nonneg _)
      (displacement_posPart S (r p) v) 2

def minimum (v g : Lp ℝ 2 μ) : Lp ℝ 2 μ := v - Lp.posPart (v - g)

theorem minimum_apply (v g : Lp ℝ 2 μ) :
    ⇑(minimum v g) =ᵐ[μ] fun x => min (v x) (g x) := by
  filter_upwards [Lp.coeFn_sub v (Lp.posPart (v-g)),Lp.coeFn_posPart (v-g),
    Lp.coeFn_sub v g] with x h₁ h₂ h₃
  simp only [minimum,h₁,h₂,h₃,Pi.sub_apply]
  rcases le_total (v x) (g x) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),sub_zero,min_eq_left h]
  · rw [max_eq_left (sub_nonneg.mpr h),sub_sub_cancel,min_eq_right h]

theorem Fixed.minimum (hv : S.koopman.Fixed u F r v) (hg : S.koopman.Fixed u F r g) :
    S.koopman.Fixed u F r (minimum v g) :=
  hv.sub (hv.sub hg).posPart

variable [IsFiniteMeasure μ]

abbrev oneVec (μ : Measure X) [IsFiniteMeasure μ] := event μ MeasurableSet.univ

theorem one_apply : ⇑(oneVec μ) =ᵐ[μ] fun _ => 1 := by
  simpa only [oneVec,indicator_univ] using (event_apply (μ := μ) MeasurableSet.univ)

theorem Fixed.one : S.koopman.Fixed u F r (oneVec μ) := by
  apply fixed_of_invariant
  intro q
  rw [oneVec,S.koopman_indicator]
  rfl

def truncate (a : ℝ) (v : Lp ℝ 2 μ) (n : ℕ) :=
  minimum (oneVec μ) ((n:ℝ) • Lp.posPart (v - a • oneVec μ))

theorem Fixed.truncate (hv : S.koopman.Fixed u F r v) (a : ℝ) (n : ℕ) :
    S.koopman.Fixed u F r (truncate a v n) :=
  Fixed.one.minimum (((hv.sub (Fixed.one.smul a)).posPart).smul (n:ℝ))

theorem truncate_apply (v : Lp ℝ 2 μ) (a : ℝ) (n : ℕ) :
    ⇑(truncate a v n) =ᵐ[μ] fun x => min 1 ((n:ℝ) * max (v x - a) 0) := by
  filter_upwards [minimum_apply (oneVec μ) ((n:ℝ) • Lp.posPart (v - a • oneVec μ)),
    Lp.coeFn_smul (n:ℝ) (Lp.posPart (v - a • oneVec μ)),Lp.coeFn_posPart (v - a • oneVec μ),
    Lp.coeFn_sub v (a • oneVec μ),Lp.coeFn_smul a (oneVec μ),one_apply (μ := μ)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [truncate,h₁,h₂,h₃,h₄,h₅,h₆,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one]

end Pythagorean.Spectrum.Unitary
