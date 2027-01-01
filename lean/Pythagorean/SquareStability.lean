import Pythagorean.SquareAnnihilation
import Pythagorean.JointFirst
import Pythagorean.SquareMixing

/-!
# Weighted relative mixing for each closed base

The two outside ratios appearing in the stability estimate are inverses
of the first ratio and of the ratio of the legs. Their nontrivial
scalar tests vanish by the same character argument.
-/

noncomputable section

namespace Pythagorean

open Filter MeasureTheory Set Spectrum Relative Joint Successive Sieve
open scoped Topology InnerProductSpace

namespace Joint

theorem HaarLimit.inv {r : Param → D} (h : HaarLimit r) :
    HaarLimit (fun p => (r p)⁻¹) := by
  intro χ hc
  have hx : χ⁻¹ ≠ 1 := inv_ne_one.mpr hc
  simpa only [MonoidHom.inv_apply,map_inv] using h hx

theorem haar_outside (hs : Cube.Structure) (j : Param → ℕ)
    (hj : j = Param.second ∨ j = Param.third) : HaarLimit (ratio j) := by
  rcases hj with rfl | rfl
  · change HaarLimit (fun p => posNat p.second / posNat p.first)
    simpa only [legRatio,inv_div] using (ratio_haar hs).inv
  change HaarLimit (fun p => posNat p.third / posNat p.first)
  simpa only [legOne,inv_div] using (first_haar hs).inv

end Joint

variable {X ι : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}

namespace RelativeSquare

theorem bounded_rep {f : X → ℝ} (hf : Integrable f μ)
    (hb : ∃ L : ℝ, ∀ᵐ x ∂μ, |f x| ≤ L) : ∃ b : Test μ, ⇑b.v =ᵐ[μ] f := by
  obtain ⟨L,hL⟩ := hb
  have hu : ∀ᵐ x ∂μ, ‖f x‖ ≤ |L| + 1 := by
    filter_upwards [hL] with x hx
    rw [Real.norm_eq_abs]
    linarith [le_abs_self L]
  have h : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable (|L| + 1) hu
  refine ⟨⟨h.toLp f,|L| + 1,by positivity,?_⟩,h.coeFn_toLp⟩
  filter_upwards [hu,h.coeFn_toLp] with x hx hy
  rw [hy,← Real.norm_eq_abs]
  exact hx

def flag {A : Set X} (ha : MeasurableSet A) : Test μ where
  v := event μ ha
  bound := 1
  positive := one_pos
  bounded := by
    filter_upwards [event_apply (μ := μ) ha] with x hx
    by_cases hy : x ∈ A <;> simp [hx,hy]

variable [StandardBorelSpace X] (d : Copy.Base μ μ id U) (hi : T.Invariant U)
  (b : Test μ) {A : Set X}

theorem energy_tensor {f : X → ℝ} (hb : ⇑b.v =ᵐ[μ] f) (ha : MeasurableSet A) (q : D) :
    ⟪(diagonal d hi).koopman.T q (tensor d b b.v),
      tensor d (flag ha) (flag (μ := μ) ha).v⟫_ℝ = pairEnergy T A f q U := by
  rw [tensor_act]
  refine (diagonal_pair d (b.act T q) (flag ha)).trans ?_
  have ht : (fun x => (b.act T q).v x * (flag (μ := μ) ha).v x) =ᵐ[μ] pairTest T A f q := by
    filter_upwards [b.act_apply T q,(T.preserves q).quasiMeasurePreserving.ae hb,
      event_apply (μ := μ) ha] with x h₁ h₂ h₃
    by_cases hx : x ∈ A <;> simp [flag,pairTest,hx,h₁,h₂,h₃]
  exact integral_congr_ae ((condExp_congr_ae (m := U) ht).mono fun _ h => congrArg (· ^ 2) h)

include d hi in
theorem mixing {w : Family ι} (hc : Family.ClosedFactor T w U) (hs : ScalarLimit w.u w.lim w.r)
    (hz : Cube.Structure) : SquareMixing T weights five U := by
  intro f hf h₀ hL A ha j hj
  obtain ⟨b,hb⟩ := bounded_rep hf hL
  have hv : Centered μ U (⇑b.v) := fun B hB =>
    (integral_congr_ae (ae_restrict_of_ae hb)).trans (h₀ B hB)
  have ht := all_ratios d hi b w hc hs hv (haar_outside hz j hj)
  let v := tensor d (flag ha) (event μ ha)
  have hh : Tendsto (fun i => ⟪meanTensor d hi b (weights i) (ratio j),v⟫_ℝ) five
      (𝓝 ⟪(0 : Lp ℝ 2 d.law),v⟫_ℝ) := ht.inner (tendsto_const_nhds (x := v))
  rw [inner_zero_left] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  rw [meanTensor,Unitary.inner_avg]
  exact (weights i).mean_congr fun p _ => energy_tensor d hi b hb ha _

end RelativeSquare

variable [StandardBorelSpace X]

theorem Cube.Structure.square_mixing (hs : Cube.Structure)
    (hc : Family.ClosedFactor T secondFamily U) : SquareMixing T weights five U :=
  RelativeSquare.mixing (RelativeSquare.square hc.1 μ) hc.2.1 hc
    (second_scalar hs.scalar_cancellation) hs

theorem Cube.Structure.mixing_base (hs : Cube.Structure) {F : Filter Five} (hp : F ≤ five)
    (T : Action μ) : RatioMixing T weights F (Joint.base T) := by
  have hc := Family.least_closed T secondFamily
  have hh := (hs.square_mixing hc).ratio hc.1
  exact fun f hf hz A ha j hj => (hh f hf hz A ha j hj).mono_left hp

end Pythagorean

