import Pythagorean.Mixing
import Pythagorean.Ergodic

/-!
# Sizes of finite families carried injectively by positive integers

A nondecreasing natural-valued process over a probability preserving
map is almost surely unchanged. The positive integers generate the
positive rationals, so joint ergodicity then makes its size constant.
-/

noncomputable section

namespace Pythagorean

open Set Filter MeasureTheory

theorem denominator (q : D) :
    ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ posNat d * q = posNat n := by
  obtain ⟨d,hd,h⟩ := clear_denominators ({()} : Finset Unit) (fun _ => q.val) (fun _ => q.2)
  obtain ⟨n,hn,hq⟩ := h () (by simp)
  refine ⟨d,n,hd,hn,Subtype.ext ?_⟩
  change (posNat d).val * q.val = (posNat n).val
  rw [posNat_val hd,posNat_val hn]
  exact hq

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {T : Action μ} {f : Y → ℕ}

theorem Action.static_size (hf : Measurable f) {q : D}
    (h : ∀ᵐ y ∂μ, f y ≤ f (T.T q y)) : f ∘ T.T q =ᵐ[μ] f := by
  let A := fun n => {y | f y ≤ n}
  have hm (n) : MeasurableSet (A n) := measurableSet_le hf measurable_const
  have he (n) : T.T q ⁻¹' A n =ᵐ[μ] A n := by
    refine ae_eq_of_ae_subset_of_measure_ge ?_
      ((T.preserves q).measure_preimage (hm n).nullMeasurableSet).ge
      ((T.preserves q).measurable (hm n)).nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [h] with y hy hy'
    exact hy.trans hy'
  filter_upwards [h,ae_all_iff.mpr he] with y hy hz
  have hmem : T.T q y ∈ A (f y) ↔ y ∈ A (f y) := iff_of_eq (hz _)
  exact le_antisymm (hmem.mpr (show f y ≤ f y from le_rfl)) hy

theorem Action.rational_size (hf : Measurable f)
    (h : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂μ, f y ≤ f (T.T (posNat n) y)) (q : D) :
    f ∘ T.T q =ᵐ[μ] f := by
  obtain ⟨d,n,hd,hn,he⟩ := denominator q
  filter_upwards [(T.preserves q).quasiMeasurePreserving.ae (Action.static_size hf (h d hd)),
    Action.static_size hf (h n hn)] with y hy hy'
  simp only [Function.comp_apply,← T.mul,he] at hy hy' ⊢
  exact hy.symm.trans hy'

theorem Action.constant_size (herg : Invariant.JointlyErgodic T.T μ) (hf : Measurable f)
    (h : ∀ n : ℕ, 0 < n → ∀ᵐ y ∂μ, f y ≤ f (T.T (posNat n) y)) :
    ∃ s : ℕ, ∀ᵐ y ∂μ, f y = s := by
  let A := fun s => {y | f y = s}
  have hm (s) : MeasurableSet (A s) := measurableSet_eq_fun hf measurable_const
  have hi (s) (q) : T.T q ⁻¹' A s =ᵐ[μ] A s := by
    filter_upwards [Action.rational_size hf h q] with y hy
    change (f (T.T q y) = s) = (f y = s)
    rw [show f (T.T q y) = f y from hy]
  by_contra hne
  have hz (s) : μ (A s) = 0 :=
    (herg (A s) (hm s) (hi s)).resolve_right fun hs => hne ⟨s,ae_iff.mpr hs⟩
  have he : ⋃ s, A s = univ := by ext; simp [A]
  have hh := measure_iUnion_null hz
  rw [he,measure_univ] at hh
  exact one_ne_zero hh

end Pythagorean
