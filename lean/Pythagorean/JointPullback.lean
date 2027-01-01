import Pythagorean.JointErgodic

/-!
# Pulling a centred event and its averages up a factor map
-/

noncomputable section

namespace Pythagorean.Joint

open Filter MeasureTheory Set Spectrum
open scoped Topology InnerProductSpace

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {S : Action μ} {T : Action ν} {π : Y → X} (hp : MeasurePreserving π ν μ)

def pull : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 ν :=
  Lp.compMeasurePreservingₗᵢ ℝ π hp

theorem pull_apply (f : Lp ℝ 2 μ) : ⇑(pull hp f) =ᵐ[ν] f ∘ π :=
  Lp.coeFn_compMeasurePreserving f hp

theorem pull_action (he : ∀ q, ∀ᵐ y ∂ν, π (T.T q y) = S.T q (π y))
    (q : D) (f : Lp ℝ 2 μ) :
    pull hp (S.koopman.T q f) = T.koopman.T q (pull hp f) := by
  apply Lp.ext
  filter_upwards [pull_apply hp (S.koopman.T q f),hp.quasiMeasurePreserving.ae (S.koopman_apply q f),
    T.koopman_apply q (pull hp f),(T.preserves q).quasiMeasurePreserving.ae (pull_apply hp f),
    he q] with y h₁ h₂ h₃ h₄ h₅
  simp only [h₁,h₃,Function.comp_apply,h₂,h₄,h₅]

theorem pull_mean (he : ∀ q, ∀ᵐ y ∂ν, π (T.T q y) = S.T q (π y))
    {ι : Type} {F : Filter ι} {w : ι → Weights} {r : Param → D} {f : Lp ℝ 2 μ}
    (hf : Tendsto (fun i => S.koopman.avg (w i) r f) F (𝓝 0)) :
    Tendsto (fun i => T.koopman.avg (w i) r (pull hp f)) F (𝓝 0) := by
  have ht := ((pull hp).continuous.tendsto _).comp hf
  rw [map_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,Unitary.avg,Polynomial.apply,map_sum,map_smul,pull_action hp he]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set X}

theorem pull_event (ha : MeasurableSet A) :
    pull hp (event μ ha) = event ν (hp.measurable ha) := by
  apply Lp.ext
  filter_upwards [pull_apply hp (event μ ha),hp.quasiMeasurePreserving.ae (event_apply ha),
    event_apply (μ := ν) (hp.measurable ha)] with y h₁ h₂ h₃
  simp only [h₁,h₃,Function.comp_apply,h₂]
  by_cases hy : π y ∈ A <;> simp [hy]

theorem pull_centre (ha : MeasurableSet A) :
    pull hp (centre μ ha) = centre ν (hp.measurable ha) := by
  have he : ν.real (π ⁻¹' A) = μ.real A :=
    congrArg ENNReal.toReal (hp.measure_preimage ha.nullMeasurableSet)
  rw [centre,centre,map_sub,map_smul,pull_event,he]
  have hh : pull hp (Unitary.oneVec μ) = Unitary.oneVec ν := by
    rw [Unitary.oneVec,pull_event]
    rfl
  rw [hh]

end Pythagorean.Joint

