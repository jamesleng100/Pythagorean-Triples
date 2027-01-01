import Pythagorean.LawProbes

/-!
# One conditional expectation per event suffices for separation

Let p be the projection of the centred event onto the test factor.
The selector bound gives zero integral of p on the event, which
equals the squared norm of p. Thus every test on the factor separates.
-/

noncomputable section

namespace Pythagorean.Relative.Family

open MeasureTheory Filter Set Spectrum Joint
open scoped InnerProductSpace Topology

variable {ι X Ω : Type} {U : MeasurableSpace Ω} [n : MeasurableSpace Ω]
  [m : MeasurableSpace X] {μ : Measure X} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {T : Action ρ} {S : Action μ} {π : Ω → X} {w : Family ι}

def Decays (T : Action ρ) (w : Family ι) (f : Lp ℝ 2 ρ) : Prop :=
  Tendsto (fun i => (w.u i).mean fun p => (w.u i).mean fun q =>
    |⟪T.koopman.T (w.r p) f,T.koopman.T (w.r q) f⟫_ℝ|) w.lim (𝓝 0)

theorem projection_mixing {A : Set Ω} (ha : MeasurableSet A) {hu : U ≤ n}
    (h : Decays T w (project hu (centre ρ ha))) :
    MixingTest T w (ρ[⇑(centre ρ ha) | U]) := by
  refine ⟨integrable_condExp,⟨1,one_pos,ae_bdd_abs_condExp_of_ae_bdd_abs (centre_bound ha)⟩,?_⟩
  let f := project hu (centre ρ ha)
  let g := ρ[⇑(centre ρ ha) | U]
  have hq (p) : ⇑(T.koopman.T (w.r p) f) =ᵐ[ρ] translates w T g p :=
    (T.koopman_apply _ _).trans
      ((T.preserves _).quasiMeasurePreserving.ae (project_apply hu (centre ρ ha)))
  unfold Decays at h
  refine h.congr' (Eventually.of_forall fun i => (w.u i).mean_congr fun p _ =>
    (w.u i).mean_congr fun q _ => congrArg abs ?_)
  change ⟪T.koopman.T (w.r p) f,T.koopman.T (w.r q) f⟫_ℝ = correlation ρ (translates w T g) p q
  rw [real_inner_comm,L2.inner_def,correlation]
  apply integral_congr_ae
  filter_upwards [hq p,hq q] with x hp hq'
  rw [hp,hq']
  rfl

theorem event_projection {A : Set Ω} (ha : MeasurableSet A) (hu : U ≤ n)
    (hz : (∫ x in A, (ρ[⇑(centre ρ ha) | U]) x ∂ρ) = 0) :
    project hu (centre ρ ha) = 0 := by
  let v := centre ρ ha
  let f := project hu v
  have hv : ⟪event ρ ha,f⟫_ℝ = 0 := by
    rw [event_integral]
    exact (integral_congr_ae (ae_restrict_of_ae (project_apply hu v))).trans hz
  have hc : ⟪Unitary.oneVec ρ,f⟫_ℝ = 0 := by
    rw [Unitary.oneVec,event_integral,setIntegral_univ]
    rw [integral_congr_ae (project_apply hu v),integral_condExp hu]
    rw [← setIntegral_univ,← event_integral MeasurableSet.univ]
    simp only [v,centre,Unitary.oneVec,inner_sub_right,real_inner_smul_right,event_inner,
      univ_inter,probReal_univ,mul_one,sub_self]
  have he : ⟪f,f⟫_ℝ = 0 := by
    refine (project_inner hu v f (project_measurable hu v)).trans ?_
    rw [show v = event ρ ha - ρ.real A • Unitary.oneVec ρ from rfl,
      inner_sub_left,real_inner_smul_left,hv,hc,mul_zero,sub_zero]
  rw [real_inner_self_eq_norm_sq] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem projection_separation [IsProbabilityMeasure μ]
    (hp : MeasurePreserving π ρ μ) (he : ∀ q, ∀ᵐ x ∂ρ, π (T.T q x) = S.T q (π x))
    (hu : U ≤ n) (hi : T.Invariant U)
    (hd : ∀ A : Set X, ∀ ha : MeasurableSet A,
      Decays T w (project hu (centre ρ (hp.measurable ha)))) :
    Separated ρ π (probes ρ U) (least S w) := by
  refine separated_least hp.measurable (fun _ h => h.2) ?_
  intro W hW A ha g hg
  let _ : MeasurableSpace X := m
  have h₁ := projection_mixing _ (hd A ha.1)
  have h₂ := separated_product hW.2.2 hi stronglyMeasurable_condExp.measurable h₁
  have hz := ha.orthogonal hW.1 hp he h₁ h₂
  exact separated_event _ hu (event_projection _ hu hz) hg

end Pythagorean.Relative.Family

