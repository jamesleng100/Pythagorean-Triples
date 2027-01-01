import Pythagorean.LawRatios

/-!
# Two-coordinate tests with a base rectangle
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set Joint Relative Sieve Successive
open scoped Topology

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ} {f : X → ℝ}

theorem Cube.Structure.six_mixing [StandardBorelSpace X] (hs : Cube.Structure)
    (hc : Family.ClosedFactor T secondFamily U) (hf : Integrable f μ) (hz : Centered μ U f)
    {E : Set X} (he : MeasurableSet E) {i j : Position} (hij : i ≠ j) :
    Tendsto (fun k => (weights k).mean fun p => pairNorm T E f (i.quot j p) U)
      five (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hcg,hbg,herr⟩ := hz.approximate hc.1 hf (half_pos hε)
  let z : Param → ℝ := fun p => pairNorm T E g (i.quot j p) U
  have hb := RelativeSquare.six_energies hs hc hg hcg hbg he hij
  have he2 : 0 < (ε/2)^2 := by positivity
  filter_upwards [hb.eventually (Iio_mem_nhds he2)] with k hk
  have hsq : ((weights k).mean z)^2 < (ε/2)^2 :=
    ((weights k).square_mean_le z).trans_lt (((weights k).mean_mono
      (fun p => pairNorm_square (W := U) T E (i.quot j p) hbg)).trans_lt hk)
  have hlt : (weights k).mean z < ε/2 := by nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    ((weights k).mean_nonneg (fun p => pairNorm_nonneg (W := U) T E f (i.quot j p)))]
  have hm := (weights k).mean_mono (fun p =>
    pairNorm_approx (W := U) T he hf hg (i.quot j p))
  rw [Weights.mean_add,Weights.mean_const] at hm
  exact hm.trans_lt ((add_lt_add hlt herr).trans_eq (add_halves _))

theorem Position.cancel (i j : Position) (T : Action μ) (p : Param) (x : X) :
    T.T (i.quot j p) (T.T (j.scale p) x) = T.T (i.scale p) x := by
  rw [← T.mul,quot,div_mul_cancel]

theorem Position.bound (i j : Position) (hu : U ≤ m) (hi : T.Invariant U)
    {A B C E : Set X} (ha : MeasurableSet[U] A) (hb : MeasurableSet[U] B)
    (hc : MeasurableSet[U] C) (he : MeasurableSet E)
    (hf : Integrable f μ) (p : Param) :
    |∫ x in T.sample p ⁻¹' (j.view ⁻¹' E ∩ (A ×ˢ (B ×ˢ C))), f (T.T (i.scale p) x) ∂μ| ≤
      pairNorm T E f (i.quot j p) U := by
  let L := T.T (Position.first.quot j p) ⁻¹' A ∩
    (T.T (Position.second.quot j p) ⁻¹' B ∩ T.T (Position.third.quot j p) ⁻¹' C)
  have hl : MeasurableSet[U] L := (hi _ _ ha).inter ((hi _ _ hb).inter (hi _ _ hc))
  have hs : T.sample p ⁻¹' (j.view ⁻¹' E ∩ (A ×ˢ (B ×ˢ C))) =
      T.T (j.scale p) ⁻¹' (L ∩ E) := by
    ext x
    simp only [L,mem_preimage,mem_inter_iff,mem_prod,sample,cancel]
    exact and_comm
  let q := i.quot j p
  have eq : (fun v => f (T.T (i.scale p) v)) =
      (fun v => (f ∘ T.T q) (T.T (j.scale p) v)) := by
    funext v
    simp [q,cancel]
  have hpair : Integrable (pairTest T E f q) μ :=
    ((T.preserves q).integrable_comp_of_integrable hf).indicator he
  rw [hs,eq,(T.preserves _).setIntegral_preimage_emb (T.embedding _),
    ← setIntegral_indicator he]
  change |∫ x in L, pairTest T E f q x ∂μ| ≤ _
  rw [← setIntegral_condExp hu hpair hl,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral integrable_condExp.norm
      (Eventually.of_forall fun _ => norm_nonneg _))

end Pythagorean

