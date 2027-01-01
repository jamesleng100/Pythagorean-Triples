import Pythagorean.CodeCanonical
import Pythagorean.CodeResidual

/-!
# A measurable scalar test with varying measures and representatives
-/

noncomputable section

namespace Pythagorean.Codes

open MeasureTheory MeasurableSpace Filter Set Function
open scoped InnerProductSpace Topology ComplexConjugate

variable {Y X ι : Type} [MeasurableSpace Y] [MeasurableSpace X]

def form (μ : Measure X) (f g : X → ℂ) : ℂ := ∫ x, conj (f x) * g x ∂μ

theorem coeff_meas {μ : Y → Measure X} [∀ y, IsProbabilityMeasure (μ y)] (hμ : Measurable μ)
    {f g : Y → X → ℂ} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g)) :
    Measurable (fun y => form (μ y) (f y) (g y)) :=
  expectation hμ (f := fun y x => conj (f y x) * g y x)
    ((Complex.continuous_conj.measurable.comp hf).mul hg)

theorem sums_meas {f : Y → ℕ → ℂ} {g : Y → ℂ} (hf : ∀ j, Measurable (fun y => f y j))
    (hg : Measurable g) : MeasurableSet {y | HasSum (f y) (g y)} := by
  have hm (s : Finset ℕ) : Measurable (fun y => ∑ j ∈ s, f y j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact measurableSet_tendsto_fun (l := atTop) (f := fun s y => ∑ j ∈ s, f y j) hm hg

def Scalar (μ : Measure X) (J : Set ℕ) (v : ℕ → X → ℂ) (u w : ι → X → ℂ) : Prop :=
  ∀ i j, HasSum (J.indicator (fun n => form μ (v n) (u i) * form μ (w j) (v n)))
    (form μ (w j) (u i))

theorem scalar_meas [Countable ι] {μ : Y → Measure X} [∀ y, IsProbabilityMeasure (μ y)]
    (hμ : Measurable μ) {J : Y → Set ℕ} (hJ : ∀ n, MeasurableSet {y | n ∈ J y})
    {v : Y → ℕ → X → ℂ} {u w : Y → ι → X → ℂ}
    (hv : ∀ n, Measurable (fun p : Y × X => v p.1 n p.2))
    (hu : ∀ i, Measurable (fun p : Y × X => u p.1 i p.2))
    (hw : ∀ i, Measurable (fun p : Y × X => w p.1 i p.2)) :
    MeasurableSet {y | Scalar (μ y) (J y) (v y) (u y) (w y)} := by
  unfold Scalar
  refine all_meas fun i => all_meas fun j => sums_meas ?_
    (coeff_meas hμ (f := fun y => w y j) (g := fun y => u y i) (hw j) (hu i))
  intro n
  have h₁ := coeff_meas hμ (f := fun y => v y n) (g := fun y => u y i) (hv n) (hu i)
  have h₂ := coeff_meas hμ (f := fun y => w y j) (g := fun y => v y n) (hw j) (hv n)
  exact (h₁.mul h₂).indicator (hJ n)

abbrev LSpace {X : Type} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

theorem form_eq {μ : Measure X} {u v : LSpace μ} {f g : X → ℂ}
    (hu : ⇑u =ᵐ[μ] f) (hv : ⇑v =ᵐ[μ] g) : form μ f g = ⟪u,v⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [RCLike.inner_apply',hx,hy]

theorem scalar_iff {μ : Measure X} {v : ℕ → LSpace μ} {u w : ι → LSpace μ}
    {g : ℕ → X → ℂ} {f k : ι → X → ℂ}
    (hv : ∀ n, ⇑(v n) =ᵐ[μ] g n) (hu : ∀ i, ⇑(u i) =ᵐ[μ] f i)
    (hw : ∀ i, ⇑(w i) =ᵐ[μ] k i) (J : Set ℕ) :
    Scalar μ J g f k ↔ ScalarTest J v u w := by
  have he (n i) := form_eq (hv n) (hu i)
  have he' (i n) := form_eq (hw i) (hv n)
  have he'' (i j) := form_eq (hw i) (hu j)
  simp only [Scalar,ScalarTest,he,he',he'']

end Pythagorean.Codes

