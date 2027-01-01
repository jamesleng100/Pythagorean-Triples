import Pythagorean.FibreLaw
import Pythagorean.Detection
import Pythagorean.LawBoxes

/-!
# Reversing the two-column projection

If the posterior of a row given the columns depends only on its
intersection with them, a column test centred given those cells
is still centred given the entire row. One may retain any extra
information measurable on the columns throughout this reversal.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory MeasurableSpace Filter Set Relative

variable {X Y Z H : Type} {V : MeasurableSpace X} {U : MeasurableSpace Y}
  {C : MeasurableSpace Z} [m : MeasurableSpace X] [n : MeasurableSpace Y]
  [k : MeasurableSpace Z] [b : MeasurableSpace H] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {ρ : Measure Z} {π : X → Y} {τ : X → Z} {σ : X → H}

theorem reverse_test (hv : V ≤ m) (hu : U ≤ n) (hp : MeasurePreserving π μ ν)
    (hl : PreservesLaw μ ν π V U) {g : X → ℝ} (hi : Integrable g μ)
    (hg : Measurable[V,inferInstance] g) (hz : Centered μ (U.comap π) g) :
    Centered μ (n.comap π) g := by
  rintro _ ⟨A,ha,rfl⟩
  let K := conditional ν hu
  let d := difference K A ∘ π
  let r := fun x => (K (π x)).real A
  have hd : Integrable d μ := hp.integrable_comp_of_integrable (difference_integrable K ha)
  have hc : Centered μ V d := hl _ (difference_integrable K ha) (difference_centered hu ha)
  have hdi : Integrable (g * d) μ :=
    hi.mul_bdd (c := 1) hd.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact difference_bound K A (π x))
  have hr : Measurable[U.comap π,inferInstance] r :=
    (mass_meas (μ := ν) hu ha).comp (Measurable.of_comap_le le_rfl)
  have hU : U.comap π ≤ m := (comap_mono hu).trans hp.measurable.comap_le
  have hri : Integrable (r * g) μ := by
    rw [mul_comm]
    refine hi.mul_bdd (c := 1) (hr.mono hU le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact (mass_range K A (π x)).2
  have he : (π ⁻¹' A).indicator g = g * d + r * g := by
    funext x
    by_cases hx : π x ∈ A <;> simp [d,r,difference,ind,hx] <;> ring
  rw [← integral_indicator (hp.measurable ha),he,integral_add' hdi hri]
  exact (congrArg₂ (· + ·) (hc.annihilates hv hd hg hdi)
    (hz.annihilates hU hi hr hri)).trans (zero_add _)

theorem reverse_with (hv : V ≤ m) (hu : U ≤ n) (hp : MeasurePreserving π μ ν)
    (hl : PreservesLaw μ ν π V U)
    (ht : MeasurePreserving τ μ ρ) (ht' : Measurable[V,k] τ) (hs : Measurable[V,b] σ)
    (hc : PreservesLaw μ ρ τ (joint (U.comap π) b σ) C) :
    PreservesLaw μ ρ τ (joint (n.comap π) b σ) C := by
  intro f hf hz
  let g := hf.aestronglyMeasurable.mk f
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : f =ᵐ[ρ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hi := hf.congr he
  have hg : Centered ρ C g := fun A ha =>
    (integral_congr_ae (ae_restrict_of_ae he.symm)).trans (hz A ha)
  have hs' := hs.mono hv le_rfl
  have hi' := ht.integrable_comp_of_integrable hi
  have ha : Centered μ (joint (n.comap π) b σ) (g ∘ τ) := by
    refine Centered.of_pi (Relative.pi _ _ _) (joint_le hp.measurable.comap_le le_rfl hs')
      ⟨univ,univ,.univ,.univ,by simp⟩ hi' ?_
    rintro _ ⟨A,B,hA,hB,rfl⟩
    rw [← setIntegral_indicator (hs' hB)]
    refine reverse_test hv hu hp hl (hi'.indicator (hs' hB))
      ((hm.comp ht').indicator (hs hB)) ?_ A hA
    intro D hD
    rw [setIntegral_indicator (hs' hB)]
    exact hc _ hi hg _ (measurableSet_generateFrom ⟨D,B,hD,hB,rfl⟩)
  have he₁ : f ∘ τ =ᵐ[μ] g ∘ τ := ht.quasiMeasurePreserving.ae he
  exact fun A hA =>
    (integral_congr_ae (ae_restrict_of_ae he₁)).trans (ha A hA)

end Pythagorean.Components

