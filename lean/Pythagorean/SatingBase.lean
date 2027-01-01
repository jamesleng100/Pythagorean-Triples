import Pythagorean.SatingErgodic

/-!
# Preservation of every finite-stage law over the limiting base
-/

noncomputable section

namespace Pythagorean.Sating.Chain

open MeasureTheory Filter Set MeasurableSpace Relative

variable (c : Chain)

abbrev floors (n : ℕ) := (c.A n).U.comap (c.atStage n)

abbrev base := ⨆ n, c.floors n

theorem floors_le (n : ℕ) : c.floors n ≤ MeasurableSpace.pi :=
  (comap_mono (c.A n).closed.1).trans (c.atStage_measurable n).comap_le

theorem base_le : c.base ≤ MeasurableSpace.pi := iSup_le c.floors_le

theorem stage_base (i : ℕ) : Measurable[c.base,(c.A i).U] (c.atStage i) :=
  Measurable.of_comap_le (le_iSup c.floors i)

variable {c} {μ : Measure c.Path}

theorem Valid.base_layers (h : c.Valid μ) : Layers μ c.floors := by
  refine ⟨c.floors_le,?_⟩
  rintro i _ ⟨B,hb,rfl⟩
  refine ⟨_,⟨_,(c.f i).base hb,rfl⟩,?_⟩
  filter_upwards [h.link i] with x hx
  exact congrArg (· ∈ B) hx

theorem Valid.represent (h : c.Valid μ) {i j : ℕ} (hij : i ≤ j)
    {f : (c.A i).X → ℝ} (hf : Integrable f (c.A i).μ) (hz : Centered (c.A i).μ (c.A i).U f) :
    ∃ g : (c.A j).X → ℝ, Integrable g (c.A j).μ ∧ Centered (c.A j).μ (c.A j).U g ∧
      f ∘ c.atStage i =ᵐ[μ] g ∘ c.atStage j := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨f,hf,hz,EventuallyEq.rfl⟩
  | succ j _ ih =>
    obtain ⟨g,hg,hg₀,he⟩ := ih
    refine ⟨g ∘ (c.f j).π,(c.f j).mp.integrable_comp_of_integrable hg,
      (c.f j).law g hg hg₀,he.trans ?_⟩
    filter_upwards [h.link j] with y hy
    exact congrArg g hy

theorem Valid.preserves (h : c.Valid μ) (i : ℕ) :
    PreservesLaw μ (c.A i).μ (c.atStage i) c.base (c.A i).U := by
  intro f hf hz
  refine h.base_layers.centered ((h.mp i).integrable_comp_of_integrable hf) i ?_
  intro j hij
  obtain ⟨g,hg,hg₀,he⟩ := h.represent hij hf hz
  rintro _ ⟨B,hb,rfl⟩
  refine (integral_congr_ae (ae_restrict_of_ae he)).trans ?_
  have hm : AEStronglyMeasurable g (μ.map (c.atStage j)) := by
    rw [(h.mp j).map_eq]
    exact hg.aestronglyMeasurable
  have ht := setIntegral_map ((c.A j).closed.1 B hb) hm (h.mp j).measurable.aemeasurable
  rw [(h.mp j).map_eq] at ht
  exact ht.symm.trans (hg₀ B hb)

theorem Valid.base_invariant [IsProbabilityMeasure μ] (h : c.Valid μ) :
    h.action.Invariant c.base := by
  intro q
  have hm : Measurable[c.base,c.base] (h.action.T q) := by
    apply Measurable.of_comap_le
    rw [base,MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    have hi : Measurable[(c.A i).U,(c.A i).U] ((c.A i).T.T q) :=
      fun B hb => (c.A i).closed.2.1 q B hb
    rw [floors,comap_comp]
    exact (hi.comp (c.stage_base i)).comap_le
  exact fun _ he => hm he

end Pythagorean.Sating.Chain

