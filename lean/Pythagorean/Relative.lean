import Pythagorean.Mixing

/-!
# Lifting a projected test to a relative extension

The joining of the two factors is realized as the sigma-algebra generated
by their rectangles. A centred test stays centred by testing a rectangle
first and using the pi-system induction theorem.
-/

noncomputable section

namespace Pythagorean.Relative

open Set MeasureTheory MeasurableSpace

variable {V Y : Type*}

def rectangles (W : MeasurableSpace V) (Z : MeasurableSpace Y) (π : V → Y) :
    Set (Set V) := {D | ∃ A B, MeasurableSet[W] A ∧ MeasurableSet[Z] B ∧ D = A ∩ π ⁻¹' B}

abbrev joint (W : MeasurableSpace V) (Z : MeasurableSpace Y) (π : V → Y) :=
  generateFrom (rectangles W Z π)

theorem pi (W : MeasurableSpace V) (Z : MeasurableSpace Y) (π : V → Y) :
    IsPiSystem (rectangles W Z π) := by
  rintro _ ⟨A,B,ha,hb,rfl⟩ _ ⟨C,D,hc,hd,rfl⟩ _
  refine ⟨A ∩ C,B ∩ D,ha.inter hc,hb.inter hd,?_⟩
  ext v
  simp only [preimage_inter, mem_inter_iff]
  tauto

theorem base_le (W : MeasurableSpace V) (Z : MeasurableSpace Y) (π : V → Y) :
    W ≤ joint W Z π := by
  intro A hA
  exact measurableSet_generateFrom ⟨A,univ,hA,MeasurableSet.univ,by simp⟩

theorem measurable_proj (W : MeasurableSpace V) (Z : MeasurableSpace Y) (π : V → Y) :
    Measurable[joint W Z π,Z] π := by
  intro B hB
  exact measurableSet_generateFrom ⟨univ,B,MeasurableSet.univ,hB,by simp⟩

variable {W : MeasurableSpace V} {U Z : MeasurableSpace Y} [m : MeasurableSpace V]
  [n : MeasurableSpace Y] {ν : Measure V} {μ : Measure Y} {π : V → Y}

theorem joint_le (hW : W ≤ m) (hZ : Z ≤ n) (hπ : Measurable π) : joint W Z π ≤ m := by
  apply generateFrom_le
  rintro _ ⟨A,B,ha,hb,rfl⟩
  exact (hW _ ha).inter (hπ (hZ _ hb))

def PreservesLaw (ν : Measure V) (μ : Measure Y) (π : V → Y)
    (W : MeasurableSpace V) (U : MeasurableSpace Y) : Prop :=
  letI : MeasurableSpace V := m
  letI : MeasurableSpace Y := n
  ∀ f : Y → ℝ, Integrable f μ → Centered μ U f → Centered ν W (f ∘ π)


theorem PreservesLaw.centered_joint (h : PreservesLaw ν μ π W U)
    (hW : W ≤ m) (hU : U ≤ Z) (hZ : Z ≤ n) (hπ : MeasurePreserving π ν μ)
    {f : Y → ℝ} (hf : Integrable f μ) (hz : Centered μ Z f) :
    Centered ν (joint W Z π) (f ∘ π) := by
  have hm := joint_le hW hZ hπ.measurable
  have hi := hπ.integrable_comp_of_integrable hf
  have huniv : (∫ v, (f ∘ π) v ∂ν) = 0 := by
    have hu := h f hf (fun L hL => hz _ (hU L hL)) univ MeasurableSet.univ
    rwa [setIntegral_univ] at hu
  refine MeasurableSpace.induction_on_inter
    (m := joint W Z π) (C := fun E _ => (∫ v in E, (f ∘ π) v ∂ν) = 0)
    rfl (pi W Z π) setIntegral_empty ?_ ?_ ?_
  · rintro E ⟨A,B,ha,hb,rfl⟩
    have hf' : Integrable (B.indicator f) μ := hf.indicator (hZ _ hb)
    have hc : Centered μ U (B.indicator f) := by
      intro D hd
      rw [setIntegral_indicator (hZ _ hb)]
      exact hz _ ((hU D hd).inter hb)
    have he := h _ hf' hc A ha
    have eq : (B.indicator f) ∘ π = (π ⁻¹' B).indicator (f ∘ π) := by
      ext v
      by_cases hv : π v ∈ B <;> simp [hv]
    rwa [eq,setIntegral_indicator (hπ.measurable (hZ _ hb))] at he
  · intro E he ih
    rw [setIntegral_compl (hm E he) hi, huniv, ih, sub_self]
  · intro s hd hs ih
    rw [integral_iUnion (fun i => hm _ (hs i)) hd hi.integrableOn]
    simp only [ih, tsum_zero]

theorem PreservesLaw.projection [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : PreservesLaw ν μ π W U) (hW : W ≤ m) (hU : U ≤ Z) (hZ : Z ≤ n)
    (hπ : MeasurePreserving π ν μ) {f : Y → ℝ} (hf : Integrable f μ) :
    (μ[f | Z]) ∘ π =ᵐ[ν] ν[f ∘ π | joint W Z π] := by
  let p := μ[f | Z]
  have hp : Integrable p μ := integrable_condExp
  have hc : Centered μ Z (f - p) := by
    intro L hl
    rw [integral_sub' hf.integrableOn hp.integrableOn]
    exact sub_eq_zero.mpr (setIntegral_condExp hZ hf hl).symm
  have hc' := h.centered_joint hW hU hZ hπ (hf.sub hp) hc
  have hi := hπ.integrable_comp_of_integrable hf
  have hi' := hπ.integrable_comp_of_integrable hp
  apply ae_eq_condExp_of_forall_setIntegral_eq (joint_le hW hZ hπ.measurable) hi
    (fun _ _ _ => hi'.integrableOn)
  · intro E hE _
    have he := hc' E hE
    change (∫ v in E, ((f ∘ π) - (p ∘ π)) v ∂ν) = 0 at he
    rw [integral_sub' hi.integrableOn hi'.integrableOn] at he
    exact (sub_eq_zero.mp he).symm
  · exact (stronglyMeasurable_condExp.comp_measurable (measurable_proj W Z π)).aestronglyMeasurable

end Pythagorean.Relative

