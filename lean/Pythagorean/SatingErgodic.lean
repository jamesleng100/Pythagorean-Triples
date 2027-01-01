import Pythagorean.SatingUnique

/-!
# Ergodicity of the inverse limit

Invariant events are independent of each finite stage by the
first-ratio projection. Stage events generate the whole product.
-/

noncomputable section

namespace Pythagorean.Sating

open MeasureTheory Set Filter Joint Spectrum Successive Sieve
open scoped Topology InnerProductSpace

theorem invariant_pairing {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : Action μ} {E B : Set X} (he : MeasurableSet E)
    (hi : ∀ q, T.T q ⁻¹' E =ᵐ[μ] E) (hb : MeasurableSet B)
    (hz : Tendsto (fun k => T.koopman.avg (weights k) legOne (centre μ hb)) five (𝓝 0)) :
    (∫ x in B, centre μ he x ∂μ) = 0 := by
  have hv : ∀ q, T.koopman.T q (event μ he) = event μ he := by
    intro q
    rw [T.koopman_indicator]
    apply Lp.ext
    filter_upwards [event_apply (μ := μ) ((T.preserves q).measurable he),
      event_apply (μ := μ) he,hi q] with x hx hy heq
    rw [hx,hy]
    change (x ∈ T.T q ⁻¹' E) = (x ∈ E) at heq
    by_cases h : x ∈ E
    · rw [indicator_of_mem (heq.mpr h),indicator_of_mem h]
    rw [indicator_of_notMem (show x ∉ T.T q ⁻¹' E from fun ht => h (heq.mp ht)),
      indicator_of_notMem h]
  have hh := (Unitary.fixed_of_invariant hv).inner hz
  rw [inner_zero_left,centre,inner_sub_left,real_inner_smul_left,Unitary.oneVec,
    event_inner,event_inner,univ_inter] at hh
  rw [← event_integral hb,centre,inner_sub_right,real_inner_smul_right,Unitary.oneVec,
    event_inner,event_inner,inter_univ,mul_comm (μ.real E)]
  exact hh.symm

namespace Chain

variable {c : Chain} {μ : Measure c.Path} [IsProbabilityMeasure μ]

theorem Valid.each (h : c.Valid μ) : Layers μ c.levels := by
  refine ⟨fun i => (c.atStage_measurable i).comap_le,?_⟩
  rintro i _ ⟨B,hb,rfl⟩
  refine ⟨_,⟨_,(c.f i).mp.measurable hb,rfl⟩,?_⟩
  filter_upwards [h.link i] with x hx
  exact congrArg (· ∈ B) hx

theorem Valid.ergodic (h : c.Valid μ) (hs : Cube.Structure) :
    Invariant.JointlyErgodic h.action.T μ := by
  intro E he hi
  have ht (i : ℕ) : Centered μ (c.levels i) (⇑(centre μ he)) := by
    rintro _ ⟨B,hb,rfl⟩
    have hz := pull_mean (T := h.action) (h.mp i) (fun q => Eventually.of_forall fun _ => rfl)
      (ergodic_mean (first_haar hs) (c.A i).ergodic hb)
    rw [pull_centre (h.mp i) hb] at hz
    exact invariant_pairing he hi ((h.mp i).measurable hb) hz
  have hc : Centered μ MeasurableSpace.pi (⇑(centre μ he)) :=
    h.each.centered ((Lp.memLp _).integrable fact_one_le_two_ennreal.elim) 0 (fun i _ => ht i)
  have hzero := hc E he
  rw [← event_integral he,centre,inner_sub_right,real_inner_smul_right,Unitary.oneVec,
    event_inner,event_inner,inter_self,inter_univ] at hzero
  have htot : μ.real E + μ.real Eᶜ = 1 := by
    rw [Measure.real,Measure.real,← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl he,measure_univ,ENNReal.toReal_one]
  have hz : μ.real E * μ.real Eᶜ = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · left
    simpa [Measure.real,ENNReal.toReal_eq_zero_iff,measure_ne_top] using h₁
  right
  simpa [Measure.real,ENNReal.toReal_eq_zero_iff,measure_ne_top] using h₂

end Chain
end Pythagorean.Sating

