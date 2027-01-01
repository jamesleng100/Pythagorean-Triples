import Pythagorean.SquareGrid
import Pythagorean.SquareThreshold
import Pythagorean.LawLeast

/-!
# A slice of the limiting kernel belongs to the closed base
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Set Spectrum Relative
open scoped Topology symmDiff

variable {X ι : Type} {U : MeasurableSpace X} [m : MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}
  (d : Copy.Base μ μ id U) (hi : T.Invariant U) (b : Test μ)
  (w : Family ι) {K : Lp ℝ 2 d.law}

theorem slice_select (K : Lp ℝ 2 d.law) (a : ℝ) {δ : ℝ} (hd : 0 < δ) (j : ι) :
    ∃ (I : Type) (_ : Finite I) (E : I → Set X) (c : Param → X → I),
      (∀ i, MeasurableSet (E i)) ∧ (∀ p i, MeasurableSet[U] {x | c p x = i}) ∧
      ∀ p, μ.real ((T.T (w.r p) ⁻¹' (slice d b K ⁻¹' Ioi a)) ∆ select E (c p)) ≤
        μ.real (strip (⇑(slice d b K)) a δ) + δ⁻¹ * (b.bound *
          (‖(diagonal d hi).koopman.T (w.r p) K - K‖ + ‖K - meanTensor d hi b (w.u j) w.r‖)) := by
  obtain ⟨I,hI,v,k,hv,hk,he⟩ := select_coefficients (U := U) T b (w.u j) w.r hd
  let E := fun i => v i ⁻¹' Ioi (a + 2*δ)
  have hE (i) : MeasurableSet (E i) := hv i measurableSet_Ioi
  refine ⟨I,hI,E,fun p => k (w.r p),hE,fun p => hk _,?_⟩
  intro p
  let q := w.r p
  let h := slice d b K
  let L := meanTensor d hi b (w.u j) w.r
  let f := (⇑h) ∘ T.T q
  have hf : Measurable f := (Lp.stronglyMeasurable h).measurable.comp (T.preserves q).measurable
  have hb : MeasurableSet (select E (k q)) :=
    select_measurable hE (fun i => d.le _ (hk q i))
  have ha : ∀ᵐ x ∂μ, |slice d (b.act T q) L x - v (k q x) x| ≤ δ := by
    filter_upwards [finite_slice d hi b (w.u j) w.r q,he q] with x hx hy
    rw [hx]
    exact hy
  have hs : μ.real (strip f a δ) = μ.real (strip (⇑h) a δ) :=
    congrArg ENNReal.toReal ((T.preserves q).measure_preimage
      ((Lp.stronglyMeasurable h).measurable measurableSet_Ioc).nullMeasurableSet)
  have ht := threshold_error (g := fun x => v (k q x) x) hf (T.koopman_apply q h)
    a hd ha hb (fun _ => Iff.rfl)
  rw [hs] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (slice_error d hi b K L q) (inv_nonneg.mpr hd.le)))

theorem slice_approximable
    (hK : Tendsto (fun i => meanTensor d hi b (w.u i) w.r) w.lim (𝓝 K))
    (hf : (diagonal d hi).koopman.Fixed w.u w.lim w.r K) (a : ℝ) :
    Family.Approximable T w U (slice d b K ⁻¹' Ioi a) := by
  have hm := (Lp.stronglyMeasurable (slice d b K)).measurable
  refine ⟨hm measurableSet_Ioi,fun ε hε => ?_⟩
  obtain ⟨δ,hd,hδ⟩ := thin_strip μ hm a hε
  let B := μ.real (strip (⇑(slice d b K)) a δ)
  have ht := ((((tendsto_const_nhds (x := K)).sub hK).norm.const_mul b.bound).const_mul δ⁻¹).const_add B
  rw [sub_self,norm_zero,mul_zero,mul_zero,add_zero] at ht
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨I,hI,E,c,hE,hc,he⟩ := slice_select d hi b w K a hd j
  let L := meanTensor d hi b (w.u j) w.r
  have hx := ((((fixed_error d hi w.r hf).add_const ‖K-L‖).const_mul b.bound).const_mul δ⁻¹).const_add B
  rw [zero_add] at hx
  refine ⟨I,hI,?_⟩
  filter_upwards [hx.eventually (gt_mem_nhds hj)] with i hi'
  refine ⟨E,c,hE,hc,((w.u i).mean_mono he).trans_lt ?_⟩
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_mul,Weights.mean_mul,
    Weights.mean_add,Weights.mean_const]
  exact hi'

theorem slice_measurable (hc : Family.ClosedFactor T w U)
    (hK : Tendsto (fun i => meanTensor d hi b (w.u i) w.r) w.lim (𝓝 K))
    (hf : (diagonal d hi).koopman.Fixed w.u w.lim w.r K) :
    Measurable[U,inferInstance] (⇑(slice d b K)) := by
  apply measurable_of_Ioi
  exact fun a => hc.2.2 _ (slice_approximable d hi b w hK hf a)

end Pythagorean.RelativeSquare

