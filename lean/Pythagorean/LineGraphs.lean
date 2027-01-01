import Pythagorean.LineJoining
import Pythagorean.LineSignal

/-!
# From two nonvanishing lines on the joining to a graph signal

The third coordinate is held fixed by translating the integration
variable. The two base factors remain measurable on the starting base.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

variable {X ι : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ} {J : Joining μ}
  {u : ι → Weights} {P : Filter ι}

def trilinear (J : Joining μ) (f g k : X → ℂ) :=
  ∫ t, (f (left t) * (g (mid t) * k (right t))).re ∂J.law

theorem trilinear_graph (h : WeightedLimit T u P J) {f g k : X → ℂ}
    (hf : Disk m f) (hg : Disk m g) (hk : Disk m k) :
    Tendsto (fun i => (u i).mean fun p => ∫ x,
      (f (T.T (legOne p) x) * (g (T.T (legTwo p) x) * k x)).re ∂μ)
      P (𝓝 (trilinear J f g k)) := by
  let c (t : Three X) := f (left t) * (g (mid t) * k (right t))
  have hc : Disk inferInstance c := (hf.comp J.fst.measurable).mul
    ((hg.comp J.snd.measurable).mul (hk.comp J.thd.measurable))
  have he (K : Joining μ) : (∫ t, (c t).re ∂K.law) = (∫ t, c t ∂K.law).re :=
    integral_re hc.integrable
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (trilinear_limit h.boxes hf hg hk)
  change Tendsto (fun i => (∫ t, c t ∂((u i).joining T).law).re) P (𝓝 (∫ t, c t ∂J.law).re) at ht
  change Tendsto _ P (𝓝 (∫ t, (c t).re ∂J.law))
  rw [he]
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  rw [← he]
  have hi (p) : Integrable (fun t => (c t).re) (μ.map (T.sample p)) := by
    letI := Measure.isProbabilityMeasure_map (μ := μ) (T.sample_measurable p).aemeasurable
    exact hc.re.integrable
  have hh := (u i).setIntegral T MeasurableSet.univ hi
  simp only [setIntegral_univ,preimage_univ] at hh
  refine hh.trans ((u i).mean_congr fun p _ => ?_)
  let a (x : X) := (f (T.T (legOne p) x) * (g (T.T (legTwo p) x) * k x)).re
  refine Eq.trans ?_ ((T.preserves (posNat p.third)).integral_comp (T.embedding _) a)
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [a,legOne,legTwo,← T.mul,div_mul_cancel]; rfl)

theorem pair_signal_of_joining [P.NeBot] (h : WeightedLimit T u P J) (hu : U ≤ m)
    (hi : T.Invariant U) {φ ψ : X → Circle} (hφ : Measurable φ) (hψ : Measurable ψ)
    {a b k : X → ℂ} (ha : Disk U a) (hb : Disk U b) (hk : Disk m k)
    (hn : trilinear J (fun x => a x * (φ x:ℂ)) (fun x => b x * (ψ x:ℂ)) k ≠ 0) :
    PairSignal T u P φ ψ U := by
  obtain ⟨v,hv,_⟩ := hk.star.rep (μ := μ)
  let w (p : Param) (x : X) := a (T.T (legOne p) x) * b (T.T (legTwo p) x)
  have hw (p) : Disk U (w p) := by
    have hm (q) : Measurable[U,U] (T.T q) := fun _ he => hi q _ he
    letI : MeasurableSpace X := U
    exact (ha.comp (hm _)).mul (hb.comp (hm _))
  refine ⟨w,v,hw,fun hz => hn (tendsto_nhds_unique ?_ hz)⟩
  have ht := trilinear_graph h ((ha.mono hu).mul (disk_circle hφ))
    ((hb.mono hu).mul (disk_circle hψ)) hk
  refine ht.congr' (Eventually.of_forall fun i => (u i).mean_congr fun p _ => ?_)
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx,starRingEnd_self_apply]
  unfold w
  congr 1
  ring

end Pythagorean.Lines

