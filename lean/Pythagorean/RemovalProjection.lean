import Pythagorean.RemovalGood

/-!
# Testing a conditional probability against another event

Symmetry converts a question about the event being conditioned
to a question about the test set. The latter extends by π-system induction.
-/

noncomputable section

namespace Pythagorean.Removal

open Set Filter MeasureTheory MeasurableSpace

variable {Ω : Type} {W A L : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U V : Set Ω}

omit [IsFiniteMeasure μ] in
theorem event_integral (μ : Measure Ω) (hu : MeasurableSet U) (V : Set Ω) :
    (∫ x in V, event U x ∂μ) = μ.real (U ∩ V) := by
  rw [event,setIntegral_indicator hu,setIntegral_const,smul_eq_mul,mul_one,inter_comm]

theorem chance_product (μ : Measure Ω) [IsFiniteMeasure μ] (hw : W ≤ m)
    (U : Set Ω) (hv : MeasurableSet V) :
    (∫ x in V, chance μ W U x ∂μ) = ∫ x, (chance μ W U * chance μ W V) x ∂μ := by
  have he : chance μ W U * event V = V.indicator (chance μ W U) := by
    ext x
    by_cases hx : x ∈ V <;> simp [event,hx]
  have hi : Integrable (chance μ W U * event V) μ := by
    rw [he]
    exact integrable_condExp.indicator hv
  have hp : μ[chance μ W U * event V | W] =ᵐ[μ] chance μ W U * chance μ W V :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hi (event_integrable hv)
  rw [← integral_congr_ae hp,integral_condExp hw,he,integral_indicator hv]

theorem chance_symm (μ : Measure Ω) [IsFiniteMeasure μ] (hw : W ≤ m)
    (hu : MeasurableSet U) (hv : MeasurableSet V) :
    (∫ x in V, chance μ W U x ∂μ) = ∫ x in U, chance μ W V x ∂μ := by
  rw [chance_product μ hw _ hv,chance_product μ hw _ hu,mul_comm]

theorem extend_integral {H : Set (Set Ω)} (ha : A ≤ m) (hA : A = generateFrom H)
    (hp : IsPiSystem H) (ht : univ ∈ H)
    (hu : MeasurableSet U) {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∀ V ∈ H, (∫ x in V, f x ∂μ) = μ.real (U ∩ V))
    (hv : MeasurableSet[A] V) :
    (∫ x in V, f x ∂μ) = μ.real (U ∩ V) := by
  have hi := hf.sub (event_integrable (μ := μ) hu)
  have eq (B : Set Ω) : (∫ x in B, (f - event U) x ∂μ) = 0 ↔
      (∫ x in B, f x ∂μ) = μ.real (U ∩ B) := by
    rw [integral_sub' hf.integrableOn (event_integrable hu).integrableOn,
      event_integral μ hu,sub_eq_zero]
  have hz := (eq _).mpr (h _ ht)
  rw [setIntegral_univ] at hz
  refine (eq _).mp (MeasurableSpace.induction_on_inter
    (m := A) (C := fun E _ => (∫ x in E, (f - event U) x ∂μ) = 0)
    hA hp setIntegral_empty (fun B hb => (eq _).mpr (h B hb)) ?_ ?_ V hv)
  · intro E he ih
    rw [setIntegral_compl (ha E he) hi,hz,ih,sub_self]
  intro s hd hs ih
  rw [integral_iUnion (fun i => ha _ (hs i)) hd hi.integrableOn]
  simp only [ih,tsum_zero]

theorem chance_unique (hw : W ≤ m) (hl : L ≤ W) (hu : MeasurableSet U)
    (h : ∀ V, MeasurableSet[W] V → (∫ x in V, chance μ L U x ∂μ) = μ.real (U ∩ V)) :
    chance μ L U =ᵐ[μ] chance μ W U := by
  apply ae_eq_condExp_of_forall_setIntegral_eq hw (event_integrable hu)
    (fun _ _ _ => integrable_condExp.integrableOn)
  · intro V hv _
    rw [event_integral μ hu]
    exact h V hv
  exact (stronglyMeasurable_condExp.mono hl).aestronglyMeasurable

end Pythagorean.Removal

