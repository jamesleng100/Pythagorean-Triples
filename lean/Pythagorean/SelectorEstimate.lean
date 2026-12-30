import Pythagorean.Gram
import Pythagorean.Separation

/-!
# Cost of a selector in terms of scalar correlations

The arbitrary sets in the fixed family do not enter the correlation
estimate. Only the sets deciding which member is used must be in the base.
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set Filter

variable {Ω X I : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {π : Ω → X}
  {f : Param → Ω → ℝ}

def correlation (ρ : Measure Ω) (f : Param → Ω → ℝ) (p q : Param) : ℝ :=
  ∫ x, f p x * f q x ∂ρ

def energy (ρ : Measure Ω) (f : Param → Ω → ℝ) (w : Weights) : ℝ :=
  w.mean fun p => w.mean fun q => |correlation ρ f p q|

def Uncorrelated (ρ : Measure Ω) (π : Ω → X) (f : Param → Ω → ℝ)
    (W : MeasurableSpace X) : Prop :=
  ∀ p q A, MeasurableSet[W] A →
    (∫ x in π ⁻¹' A, f p x * f q x ∂ρ) = ρ.real (π ⁻¹' A) * correlation ρ f p q

theorem Uncorrelated.bound (h : Uncorrelated ρ π f W) (w : Weights)
    (hp : Measurable π) (hW : W ≤ m) (hf : ∀ p, Integrable (f p) ρ)
    (hff : ∀ p q, Integrable (fun x => f p x * f q x) ρ)
    {A : Param → Set X} (ha : ∀ p, MeasurableSet[W] (A p)) (E : Set Ω) :
    |w.mean (fun p => ∫ x in E, (π ⁻¹' A p).indicator (f p) x ∂ρ)| ≤
      Real.sqrt (energy ρ f w) := by
  let g (p : Param) := (π ⁻¹' A p).indicator (f p)
  have hg (p) : Integrable (g p) ρ := (hf p).indicator (hp (hW _ (ha p)))
  have he (p q) : (fun x => g p x * g q x) =
      (π ⁻¹' (A p ∩ A q)).indicator (fun x => f p x * f q x) := by
    funext x
    by_cases h₁ : π x ∈ A p <;> by_cases h₂ : π x ∈ A q <;> simp [g,h₁,h₂]
  have hgg (p q) : Integrable (fun x => g p x * g q x) ρ := by
    rw [he]
    exact (hff p q).indicator (hp (hW _ ((ha p).inter (ha q))))
  refine (w.gram_bound hg hgg E).trans (Real.sqrt_le_sqrt (w.mean_mono fun p =>
    w.mean_mono fun q => ?_))
  rw [he,integral_indicator (hp (hW _ ((ha p).inter (ha q)))),
    h p q _ ((ha p).inter (ha q))]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul,abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

omit [IsProbabilityMeasure ρ] in
theorem integral_select [Fintype I] (hp : Measurable π)
    {E : I → Set X} {b : X → I} (hE : ∀ i, MeasurableSet (E i))
    (hb : ∀ i, MeasurableSet {x | b x = i}) {g : Ω → ℝ} (hg : Integrable g ρ) :
    (∫ x in π ⁻¹' select E b, g x ∂ρ) =
      ∑ i, ∫ x in π ⁻¹' E i, (π ⁻¹' {x | b x = i}).indicator g x ∂ρ := by
  classical
  rw [← integral_indicator (hp (select_measurable hE hb))]
  let a (i : I) := (π ⁻¹' E i).indicator ((π ⁻¹' {x | b x = i}).indicator g)
  have he : (π ⁻¹' select E b).indicator g = fun x => ∑ i, a i x := by
    funext x
    rw [Finset.sum_eq_single (b (π x))]
    · unfold a
      by_cases hx : π x ∈ E (b (π x))
      · rw [indicator_of_mem (show x ∈ π ⁻¹' select E b from hx),
          indicator_of_mem (show x ∈ π ⁻¹' E (b (π x)) from hx),
          indicator_of_mem (show x ∈ π ⁻¹' {t | b t = b (π x)} from rfl)]
      · rw [indicator_of_notMem (show x ∉ π ⁻¹' select E b from hx),
          indicator_of_notMem (show x ∉ π ⁻¹' E (b (π x)) from hx)]
    · intro i _ hi
      by_cases hx : π x ∈ E i <;> simp [a,Ne.symm hi,hx]
    · simp
  have hi (i) : Integrable (a i) ρ := (hg.indicator (hp (hb i))).indicator (hp (hE i))
  rw [he,integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hp (hE i))

theorem Uncorrelated.select_bound [Fintype I] (h : Uncorrelated ρ π f W) (w : Weights)
    (hp : Measurable π) (hW : W ≤ m) (hf : ∀ p, Integrable (f p) ρ)
    (hff : ∀ p q, Integrable (fun x => f p x * f q x) ρ)
    {E : I → Set X} {b : Param → X → I}
    (hE : ∀ i, MeasurableSet (E i)) (hb : ∀ p i, MeasurableSet[W] {x | b p x = i}) :
    |w.mean (fun p => ∫ x in π ⁻¹' select E (b p), f p x ∂ρ)| ≤
      (Fintype.card I : ℝ) * Real.sqrt (energy ρ f w) := by
  let a := fun i p => ∫ x in π ⁻¹' E i, (π ⁻¹' {x | b p x = i}).indicator (f p) x ∂ρ
  have he : (fun p => ∫ x in π ⁻¹' select E (b p), f p x ∂ρ) = fun p => ∑ i, a i p :=
    funext fun p => integral_select hp hE (fun i => hW _ (hb p i)) (hf p)
  rw [he,w.mean_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hl (i : I) : |w.mean (a i)| ≤ Real.sqrt (energy ρ f w) :=
    h.bound w hp hW hf hff (fun p => hb p i) _
  exact (Finset.sum_le_sum (fun i _ => hl i)).trans_eq (by simp)

end Pythagorean.Relative
