import Pythagorean.Orthogonal

/-!
# A sufficient decomposition on the opposite coordinates

Each centred test is replaced, as far as the first marginal can see,
by a bounded test with vanishing scalar correlations. The centred products
of two translates must still belong to the original test family.
-/

noncomputable section

namespace Pythagorean.Relative

open MeasureTheory Set Filter

variable {Ω X : Type} {W : MeasurableSpace X} [m : MeasurableSpace X]
  [MeasurableSpace Ω] {μ : Measure X} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {π : Ω → X} {S : Action μ} {T : Action ρ} {w : ℕ → Weights}
  {H : Set (Ω → ℝ)} {g : Ω → ℝ}

def center (ρ : Measure Ω) (f : Ω → ℝ) : Ω → ℝ := fun x => f x - ∫ t, f t ∂ρ

def ProductsIn (ρ : Measure Ω) (H : Set (Ω → ℝ)) (f : Param → Ω → ℝ) : Prop :=
  ∀ p q, center ρ (fun x => f p x * f q x) ∈ H

def Decomposition (T : Action ρ) (w : ℕ → Weights) (π : Ω → X) (H : Set (Ω → ℝ)) : Prop :=
  ∀ h ∈ H, ∀ ε : ℝ, 0 < ε → ∃ g, MixingTest T w g ∧ ProductsIn ρ H (translates T g) ∧
    ∀ A : Set X, MeasurableSet A → |(∫ x in π ⁻¹' A, h x ∂ρ) - ∫ x in π ⁻¹' A, g x ∂ρ| < ε

omit m in
theorem Separated.uncorrelated (hs : Separated ρ π H W) (hg : MixingTest T w g)
    (hh : ProductsIn ρ H (translates T g)) :
    Uncorrelated ρ π (translates T g) W := by
  intro p q A ha
  have h₁ (i) := (T.preserves (legRatio i)).integrable_comp_of_integrable hg.1
  obtain ⟨L,_,hL⟩ := hg.2.1
  have hi : Integrable (fun x => translates T g p x * translates T g q x) ρ := by
    refine (h₁ p).mul_bdd (c := L) (h₁ q).aestronglyMeasurable ?_
    simp only [Real.norm_eq_abs]
    exact (T.preserves _).quasiMeasurePreserving.ae hL
  have hz := hs A ha _ (hh p q)
  unfold center at hz
  rw [integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at hz
  exact sub_eq_zero.mp hz

theorem Decomposition.separated [IsProbabilityMeasure μ] (h : Decomposition T w π H)
    (hh : ∀ g ∈ H, Integrable g ρ ∧ (∫ t, g t ∂ρ) = 0)
    (hp : MeasurePreserving π ρ μ) (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x)) :
    Separated ρ π H (least S w) := by
  refine separated_least hp.measurable hh ?_
  intro W hW A ha f hf
  let _ : MeasurableSpace X := m
  by_contra hn
  obtain ⟨g,hg,hprod,herr⟩ := h f hf _ (abs_pos.mpr hn)
  have hu := Separated.uncorrelated hW.2.2 hg hprod
  have he' := herr A ha.1
  rw [ha.orthogonal hW.1 hp he hg hu,sub_zero] at he'
  exact lt_irrefl _ he'

end Pythagorean.Relative
