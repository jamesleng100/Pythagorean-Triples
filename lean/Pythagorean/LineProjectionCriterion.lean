import Pythagorean.LinePairCriterion
import Pythagorean.LineGraphs

/-!
# A criterion stated entirely on the limiting joining

The second coefficient must actually see the initial test. This is
automatic for a nonzero orthogonal projection of that test.
-/

noncomputable section

namespace Pythagorean.Lines

open Filter MeasureTheory Sating Successive Sieve

theorem detected {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hu : U ≤ m)
    {φ : X → Circle} (hφ : Measurable φ) {a : X → ℂ} (ha : Disk U a)
    {f : X → ℝ} (hf : Integrable f μ)
    (hn : (∫ x, (a x * (φ x:ℂ)).re * f x ∂μ) ≠ 0) :
    ¬ Centered μ (onePhase U φ) f := by
  intro hz
  have hw : onePhase U φ ≤ m := sup_le hu hφ.comap_le
  have hφ' : Measurable[onePhase U φ,circleSpace] φ :=
    Measurable.of_comap_le le_sup_right
  have hb : Bounded (onePhase U φ) (fun x => (a x * (φ x:ℂ)).re) := by
    letI : MeasurableSpace X := onePhase U φ
    exact ((ha.mono le_sup_left).mul (disk_circle hφ')).re
  apply hn
  apply hz.annihilates hw hf hb.meas
  have h := hf.mul_bdd (c := 1) (hb.mono hw).meas.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb.bound x)
  rw [mul_comm]
  exact h

variable {P : Ultrafilter Five}

def ProjectionProblem (P : Ultrafilter Five) : Prop :=
  ∀ B : System, B.Sated P → ∀ f : B.X → ℝ, Integrable f B.μ → Centered B.μ B.U f →
    (∀ᵐ y ∂B.μ, |f y| ≤ 1) → Survives B.T weights P f →
    ∃ (d : Transport B) (x z : d.A) (a b k : B.X → ℂ),
      Disk B.U a ∧ Disk B.U b ∧ Disk B.m k ∧
      trilinear (B.triple P) (fun y => a y * (d.F x y:ℂ))
        (fun y => b y * (d.F z y:ℂ)) k ≠ 0 ∧
      (∫ y, (b y * (d.F z y:ℂ)).re * f y ∂B.μ) ≠ 0

theorem pair_of_projection (he : ProjectionProblem P) : PairProblem P := by
  intro B hb f hf hz hu ht
  obtain ⟨d,x,z,a,b,k,ha,hb',hk,hn,hh⟩ := he B hb f hf hz hu ht
  exact ⟨d,x,z,pair_signal_of_joining (B.lim P) B.closed.1 B.closed.2.1
    (d.line.entry _) (d.line.entry _) ha hb' hk hn,detected B.closed.1 (d.line.entry _) hb' hf hh⟩

theorem partitionRegular_of_projections (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (he : ProjectionProblem P) : PartitionRegular :=
  partitionRegular_of_pairs hs hp (pair_of_projection he)

theorem partitionRegular_of_all_projections (hs : Cube.Structure)
    (he : ∀ P : Ultrafilter Five, (P : Filter Five) ≤ five → ProjectionProblem P) :
    PartitionRegular :=
  partitionRegular_of_all_pairs hs fun P hp => pair_of_projection (he P hp)

end Pythagorean.Lines

