import Pythagorean.CrossReverse
import Pythagorean.CrossProduct

/-!
# A pair of independent columns conditioned on the whole row

The row projection law for two columns implies the converse formula.
Given the entire row, the joint posterior of the columns is the
product of the two posteriors given their individual shared cells.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory MeasurableSpace Filter Set Relative

variable {X Y Z : Type} {V : MeasurableSpace X} {U : MeasurableSpace Y}
  {C : MeasurableSpace Z} [m : MeasurableSpace X] [n : MeasurableSpace Y]
  [k : MeasurableSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {ρ ξ : Measure Z} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
  {π : X → Y} {τ σ : X → Z}

theorem independent_law (hc : C ≤ k)
    (h : MeasurePreserving (fun x => (τ x,σ x)) μ (ρ.prod ξ)) :
    PreservesLaw μ ρ τ (joint (C.comap τ) k σ) C := by
  have ht : MeasurePreserving τ μ ρ := measurePreserving_fst.comp h
  have hs : Measurable σ := h.measurable.snd
  have he : C.comap τ ≤ m := (comap_mono hc).trans ht.measurable.comap_le
  intro f hf hz
  refine Centered.of_pi (Relative.pi _ _ _) (joint_le he le_rfl hs)
    ⟨univ,univ,.univ,.univ,by simp⟩ (ht.integrable_comp_of_integrable hf) ?_
  rintro _ ⟨_,B,⟨A,hA,rfl⟩,hB,rfl⟩
  let q := fun x => (τ x,σ x)
  have hm : AEStronglyMeasurable (fun z : Z × Z => f z.1) (μ.map q) := by
    rw [show μ.map q = ρ.prod ξ from h.map_eq]
    exact (measurePreserving_fst.integrable_comp_of_integrable hf).aestronglyMeasurable
  change (∫ x in q ⁻¹' (A ×ˢ B), f (q x).1 ∂μ) = 0
  rw [← setIntegral_map ((hc _ hA).prod hB) hm h.measurable.aemeasurable,
    show μ.map q = ρ.prod ξ from h.map_eq,← Measure.prod_restrict,integral_fun_fst,hz A hA,
    smul_zero]

variable [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]

theorem posterior_one (hv : V ≤ m) (hu : U ≤ n) (hc : C ≤ k)
    (hp : MeasurePreserving π μ ν) (hl : PreservesLaw μ ν π V U)
    (h : MeasurePreserving (fun x => (τ x,σ x)) μ (ρ.prod ξ))
    (ht : Measurable[V,k] τ) (hs : Measurable[V,k] σ)
    (he : U.comap π ≤ C.comap τ ⊔ C.comap σ) :
    PreservesLaw μ ρ τ (joint (n.comap π) k σ) C := by
  refine reverse_with hv hu hp hl (measurePreserving_fst.comp h) ht hs
    ((independent_law hc h).restrict_base ?_)
  have hs' := measurable_proj (C.comap τ) k σ
  have hh : U.comap π ≤ joint (C.comap τ) k σ :=
    he.trans (sup_le (base_le _ _ _) ((comap_mono hc).trans hs'.comap_le))
  exact joint_le (m := joint (C.comap τ) k σ) hh le_rfl hs'

theorem posterior_pair (hv : V ≤ m) (hu : U ≤ n) (hc : C ≤ k)
    (hp : MeasurePreserving π μ ν) (hl : PreservesLaw μ ν π V U)
    (h : MeasurePreserving (fun x => (τ x,σ x)) μ (ρ.prod ξ))
    (ht : Measurable[V,k] τ) (hs : Measurable[V,k] σ)
    (he : U.comap π = C.comap τ ⊔ C.comap σ) :
    ∀ᵐ x ∂μ, MeasurePreserving (fun y => (τ y,σ y))
      (conditional μ hp.measurable.comap_le x)
      ((conditional ρ hc (τ x)).prod (conditional ξ hc (σ x))) := by
  have he' : U.comap π ≤ C.comap σ ⊔ C.comap τ := by rw [sup_comm,he]
  have hh : C.comap τ ⊔ C.comap σ ≤ n.comap π := he.ge.trans (comap_mono hu)
  have h' : MeasurePreserving (fun x => (σ x,τ x)) μ (ξ.prod ρ) :=
    Measure.measurePreserving_swap.comp h
  exact product_over_base hp.measurable.comap_le hc hc (measurePreserving_fst.comp h)
    (measurePreserving_snd.comp h) (Measurable.of_comap_le (le_sup_left.trans hh))
    (Measurable.of_comap_le (le_sup_right.trans hh))
    (posterior_one hv hu hc hp hl h ht hs he.le)
    ((posterior_one hv hu hc hp hl h' hs ht he').restrict_base (base_le _ _ _))

end Pythagorean.Components

