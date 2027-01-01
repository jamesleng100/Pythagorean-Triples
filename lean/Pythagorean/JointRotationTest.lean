import Pythagorean.JointNeighbourhood
import Pythagorean.JointEncoding
import Pythagorean.Rotation

/-!
# The compact rotation criterion without a dynamical representation hypothesis
-/

noncomputable section

namespace Pythagorean

open Filter MeasureTheory Metric Sieve Successive Spectrum TopologicalSpace
open scoped Topology InnerProductSpace

namespace Joint

variable {H : Type} [CommGroup H] [MetricSpace H] [CompactSpace H]
  [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

theorem rotation_limit (ρ : D →* H) (f : C(H,ℝ)) (r s : Param → D)
    (h : ∀ v, Tendsto (fun i =>
      (rotation ρ).koopman.avg (weights i) r v - (rotation ρ).koopman.avg (weights i) s v)
        five (𝓝 0)) :
    Tendsto (fun i => (weights i).mean fun p => f (ρ (r p)) - f (ρ (s p))) five (𝓝 0) := by
  obtain ⟨v,hv⟩ := rotation_inner ρ f
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,hδ,hd⟩ := local_average_error f (by positivity : 0 < ε/4)
  let A := ball (1:H) δ
  have hA : MeasurableSet A := measurableSet_ball
  let C := uniform.real A
  have hc : 0 < C := ball_positive hδ
  let u := event uniform hA
  let g (q) := ∫ x in A, f (ρ q*x) ∂uniform
  have ht : Tendsto (fun i => ⟪(rotation ρ).koopman.avg (weights i) r v -
      (rotation ρ).koopman.avg (weights i) s v,u⟫_ℝ) five (𝓝 ⟪(0 : Lp ℝ 2 uniform),u⟫_ℝ) :=
    (h v).inner (tendsto_const_nhds (x := u))
  rw [inner_zero_left] at ht
  have hs : Tendsto (fun i => (weights i).mean (fun p => g (r p) - g (s p))) five (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    simp only [inner_sub_left,Unitary.inner_avg,u,hv hA,Weights.mean_sub,g]
  filter_upwards [Metric.tendsto_nhds.mp hs (C*(ε/2)) (by positivity)] with i hi
  rw [Real.dist_eq,sub_zero] at hi ⊢
  let a := fun p => f (ρ (r p)) - f (ρ (s p))
  let b := fun p => g (r p) - g (s p)
  have hu (p : Param) : |C*a p - b p| ≤ C*(ε/2) := by
    have hx : |C*f (ρ (r p)) - g (r p)| ≤ ε/4*C := hd _
    have hy : |C*f (ρ (s p)) - g (s p)| ≤ ε/4*C := hd _
    unfold a b
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    constructor <;> linarith
  have hh : |C*(weights i).mean a - (weights i).mean b| ≤ C*(ε/2) := by
    rw [← Weights.mean_mul,← Weights.mean_sub]
    exact ((weights i).abs_mean _).trans (((weights i).mean_mono hu).trans_eq
      ((weights i).mean_const _))
  apply (mul_lt_mul_iff_right₀ hc).mp
  rw [← abs_of_pos hc,← abs_mul,abs_of_pos hc]
  have hab := abs_add_le (C*(weights i).mean a - (weights i).mean b) ((weights i).mean b)
  rw [sub_add_cancel] at hab
  refine hab.trans_lt ?_
  change |(weights i).mean b| < C*(ε/2) at hi
  linarith

end Joint

theorem Cube.Structure.rotation (hs : Cube.Structure)
    {P : Ultrafilter Five} (hp : (P : Filter Five) ≤ five) : RotationTest weights P := by
  intro G _ _ _ _ _ η f hf q
  let _ : MetricSpace G := metrizableSpaceMetric G
  let _ : MeasurableSpace (G × G) := borel (G × G)
  let _ : BorelSpace (G × G) := ⟨rfl⟩
  obtain ⟨ρ,a,b,ha,hb⟩ := Joint.paired_lift η
  let r (p : Param) := a (legOne p) * b (legTwo p)
  let s (p : Param) := a q * r p
  have hu (p : Param) : ρ (r p) = (η (legOne p),η (legTwo p)) := by
    unfold r
    rw [map_mul,ha,hb,Prod.mk_mul_mk,mul_one,one_mul]
  have hv (p : Param) : ρ (s p) = (η q * η (legOne p),η (legTwo p)) := by
    unfold s
    rw [map_mul,ha,hu,Prod.mk_mul_mk,one_mul]
  have ht := Joint.rotation_limit ρ ⟨f,hf⟩ r s
    (fun v => hs.joint_strong (Joint.rotation ρ).koopman v a b q)
  refine (ht.mono_left hp).congr' (Eventually.of_forall fun i => ?_)
  simp only [hu,hv,ContinuousMap.coe_mk]

end Pythagorean

