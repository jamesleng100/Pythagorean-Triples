import Pythagorean.SelectorEstimate

/-!
# The selector bound with a majorant for restricted correlations

This version allows the conditional correlations to vary over the
base. An upper bound on each restricted integral suffices.
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set Filter

variable {Ω X I : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {π : Ω → X}
  {f : Param → Ω → ℝ} {cap : Param → Param → ℝ}

def Majorized (ρ : Measure Ω) (π : Ω → X) (f : Param → Ω → ℝ)
    (W : MeasurableSpace X) (cap : Param → Param → ℝ) : Prop :=
  ∀ p q A, MeasurableSet[W] A →
    (∫ x in π ⁻¹' A, f p x * f q x ∂ρ) ≤ cap p q

def doubleMean (w : Weights) (cap : Param → Param → ℝ) :=
  w.mean fun p => w.mean (cap p)

omit m in
theorem Uncorrelated.majorized (h : Uncorrelated ρ π f W) :
    Majorized ρ π f W (fun p q => |correlation ρ f p q|) := by
  intro p q A ha
  rw [h p q A ha]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul,abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

theorem Majorized.bound (h : Majorized ρ π f W cap) (w : Weights)
    (hp : Measurable π) (hW : W ≤ m) (hf : ∀ p, Integrable (f p) ρ)
    (hff : ∀ p q, Integrable (fun x => f p x * f q x) ρ)
    {A : Param → Set X} (ha : ∀ p, MeasurableSet[W] (A p)) (E : Set Ω) :
    |w.mean (fun p => ∫ x in E, (π ⁻¹' A p).indicator (f p) x ∂ρ)| ≤
      Real.sqrt (doubleMean w cap) := by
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
  rw [he,integral_indicator (hp (hW _ ((ha p).inter (ha q))))]
  exact h p q _ ((ha p).inter (ha q))

theorem Majorized.select_bound [Fintype I] (h : Majorized ρ π f W cap) (w : Weights)
    (hp : Measurable π) (hW : W ≤ m) (hf : ∀ p, Integrable (f p) ρ)
    (hff : ∀ p q, Integrable (fun x => f p x * f q x) ρ)
    {E : I → Set X} {b : Param → X → I}
    (hE : ∀ i, MeasurableSet (E i)) (hb : ∀ p i, MeasurableSet[W] {x | b p x = i}) :
    |w.mean (fun p => ∫ x in π ⁻¹' select E (b p), f p x ∂ρ)| ≤
      (Fintype.card I : ℝ) * Real.sqrt (doubleMean w cap) := by
  let a := fun i p => ∫ x in π ⁻¹' E i, (π ⁻¹' {x | b p x = i}).indicator (f p) x ∂ρ
  have he : (fun p => ∫ x in π ⁻¹' select E (b p), f p x ∂ρ) = fun p => ∑ i, a i p :=
    funext fun p => integral_select hp hE (fun i => hW _ (hb p i)) (hf p)
  rw [he,w.mean_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hl (i : I) : |w.mean (a i)| ≤ Real.sqrt (doubleMean w cap) :=
    h.bound w hp hW hf hff (fun p => hb p i) _
  exact (Finset.sum_le_sum (fun i _ => hl i)).trans_eq (by simp)

end Pythagorean.Relative

