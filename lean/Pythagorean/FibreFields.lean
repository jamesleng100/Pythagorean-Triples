import Pythagorean.SatingKernel

/-!
# Transfer of measurable functions to almost all conditional laws

The outer null set may depend on an event. A countably generated
target suffices for a simultaneous assertion about a map.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory ProbabilityTheory MeasurableSpace Filter Set TopologicalSpace
open scoped ProbabilityTheory

variable {X Y Z : Type} [MeasurableSpace X] {μ : Measure X}

def almost (μ : Measure X) (W : X → MeasurableSpace Y) : MeasurableSpace Y where
  MeasurableSet' A := ∀ᵐ x ∂μ, MeasurableSet[W x] A
  measurableSet_empty := Eventually.of_forall fun x => @MeasurableSet.empty Y (W x)
  measurableSet_compl _ h := h.mono fun _ hx => hx.compl
  measurableSet_iUnion _ h := (ae_all_iff.mpr h).mono fun _ hx => MeasurableSet.iUnion hx

theorem le_almost {V : MeasurableSpace Y} [@CountablyGenerated Y V] {W : X → MeasurableSpace Y}
    (h : V ≤ almost μ W) : ∀ᵐ x ∂μ, V ≤ W x := by
  letI : MeasurableSpace Y := V
  letI : Countable (countableGeneratingSet Y) := countable_countableGeneratingSet.to_subtype
  have hp (A : countableGeneratingSet Y) : ∀ᵐ x ∂μ, MeasurableSet[W x] A.1 :=
    h _ (measurableSet_countableGeneratingSet A.2)
  filter_upwards [ae_all_iff.mpr hp] with x hx
  exact (generateFrom_countableGeneratingSet (α := Y)).symm.le.trans
    (generateFrom_le fun A ha => hx ⟨A,ha⟩)

theorem measurable_almost {W : X → MeasurableSpace Y} [n : MeasurableSpace Z]
    [CountablyGenerated Z] {f : Y → Z} (h : Measurable[almost μ W,n] f) :
    ∀ᵐ x ∂μ, Measurable[W x,n] f := by
  letI : @CountablyGenerated Y (n.comap f) := CountablyGenerated.comap f
  exact (le_almost h.comap_le).mono fun _ hx => Measurable.of_comap_le hx

section Relative

variable {V U : MeasurableSpace Y} [m : MeasurableSpace Y] [StandardBorelSpace Y]
  {ν : Measure Y} [IsProbabilityMeasure ν]

theorem fixed_of_constant {K : Kernel Y Y} (hk : K ∘ₘ ν = ν) {A : Set Y}
    (ha : MeasurableSet A) (c : ℝ) (he : ind A =ᵐ[ν] fun _ => c) :
    MeasurableSet[fixed ν K] A := by
  have h : ∀ᵐ y ∂ν, ∀ᵐ z ∂K y, ind A z = c :=
    Measure.ae_ae_of_ae_comp (by rw [hk]; exact he)
  refine ⟨ha,?_⟩
  filter_upwards [h,he] with y hy hy'
  filter_upwards [hy] with z hz
  have he' : ind A z = ind A y := hz.trans hy'.symm
  by_cases h₁ : z ∈ A <;> by_cases h₂ : y ∈ A <;> simp [ind,h₁,h₂] at he' ⊢

theorem upper_almost (ν : Measure Y) [IsProbabilityMeasure ν] (hu : U ≤ m) (hv : V ≤ m) :
    U ⊔ V ≤ almost ν (fun x => fixed (conditional ν hu x) (conditional (conditional ν hu x) hv)) := by
  refine sup_le ?_ ?_
  · intro A ha
    have hh := constant (μ := ν) hu (ind_meas (m := U) ha)
    exact hh.mono fun x hx => fixed_of_constant (stationary hv) (hu _ ha) (ind A x) hx
  exact fun A ha => Eventually.of_forall fun _ => le_fixed _ hv _ ha

theorem almost_measurable (ν : Measure Y) [IsProbabilityMeasure ν] (hu : U ≤ m) (hv : V ≤ m)
    {g : Y → ℝ} (hg : Measurable[U ⊔ V,inferInstance] g) :
    ∀ᵐ x ∂ν, Measurable[fixed (conditional ν hu x) (conditional (conditional ν hu x) hv),
      inferInstance] g :=
  measurable_almost (hg.mono (upper_almost ν hu hv) le_rfl)

theorem fixed_function {K : Kernel Y Y} {g : Y → ℝ}
    (hg : Measurable[fixed ν K,inferInstance] g) :
    ∀ᵐ y ∂ν, ∀ᵐ z ∂K y, g z = g y := by
  letI : Countable (countableBasis ℝ) := (countable_countableBasis ℝ).to_subtype
  have he (A : countableBasis ℝ) : ∀ᵐ y ∂ν, ∀ᵐ z ∂K y, g z ∈ A.1 ↔ g y ∈ A.1 :=
    (hg ((isBasis_countableBasis ℝ).isOpen A.2).measurableSet).2
  filter_upwards [ae_all_iff.mpr he] with y hy
  filter_upwards [ae_all_iff.mpr hy] with z hz
  by_contra hh
  have hx : g z ∈ ({g y} : Set ℝ)ᶜ := hh
  obtain ⟨B,hB,hzB,hs⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open hx
    isClosed_singleton.isOpen_compl
  exact hs ((hz ⟨B,hB⟩).mp hzB) rfl

end Relative
end Pythagorean.Components

