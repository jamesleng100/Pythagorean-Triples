import Pythagorean.LawPosition
import Pythagorean.SquareStability

/-!
# Vanishing conditional correlations at all six ordered ratios

Inverting the parameters leaves the norm of a real orthogonal average
unchanged, even for a single finite weight. This also handles the
inverse of the leg ratio whose scalar limit need not be Haar.
-/

noncomputable section

namespace Pythagorean

open MeasureTheory Filter Set Spectrum Relative Joint Successive Sieve
open scoped Topology InnerProductSpace

namespace Spectrum.Unitary

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : Unitary V} {r : Param → D} {v : V}

theorem avg_inv_sq (S : Unitary V) (w : Weights) (r : Param → D) (v : V) :
    ‖S.avg w (fun p => (r p)⁻¹) v‖^2 = ‖S.avg w r v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_avg,inner_avg]
  refine w.mean_congr fun p _ => ?_
  conv_lhs => rw [real_inner_comm,inner_avg]
  conv_rhs => rw [real_inner_comm,inner_avg]
  refine w.mean_congr fun q _ => ?_
  conv_rhs => rw [real_inner_comm]
  rw [S.coefficient,S.coefficient,inv_div_inv]

theorem zero_inverse {I : Type} {u : I → Weights} {F : Filter I}
    (h : Tendsto (fun k => S.avg (u k) r v) F (𝓝 0)) :
    Tendsto (fun k => S.avg (u k) (fun p => (r p)⁻¹) v) F (𝓝 0) := by
  apply tendsto_sq_norm_zero
  simpa only [avg_inv_sq,norm_zero,zero_pow (by decide : 2 ≠ 0)] using h.norm.pow 2

end Spectrum.Unitary

namespace RelativeSquare

variable {X : Type} {U : MeasurableSpace X} [m : MeasurableSpace X]
  [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : Action μ}

theorem six_ratios (d : Copy.Base μ μ id U) (hi : T.Invariant U) (b : Test μ)
    (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    (hb : Centered μ U (⇑b.v)) {i j : Position} (hij : i ≠ j) :
    Tendsto (fun k => meanTensor d hi b (weights k) (i.quot j)) five (𝓝 0) := by
  have h := second_scalar hs.scalar_cancellation
  have h₁ := all_ratios d hi b secondFamily hc h hb (first_haar hs)
  have h₂ := fixed_projection_zero d hi b secondFamily hc h hb
  have h₃ := all_ratios d hi b secondFamily hc h hb (ratio_haar hs)
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact h₃
  · exact h₁
  · rw [show Position.second.quot .first = fun p => (legRatio p)⁻¹ by
        funext p
        unfold legRatio
        rw [inv_div]
        rfl]
    exact Unitary.zero_inverse (u := weights) (F := five) (r := legRatio) h₃
  · exact (hij rfl).elim
  · exact h₂
  · rw [show Position.third.quot .first = fun p => (legOne p)⁻¹ by
        funext p
        unfold legOne
        rw [inv_div]
        rfl]
    exact Unitary.zero_inverse (u := weights) (F := five) (r := legOne) h₁
  · rw [show Position.third.quot .second = fun p => (legTwo p)⁻¹ by
        funext p
        unfold legTwo
        rw [inv_div]
        rfl]
    exact Unitary.zero_inverse (u := weights) (F := five) (r := legTwo) h₂
  · exact (hij rfl).elim

theorem six_energies (hs : Cube.Structure) (hc : Family.ClosedFactor T secondFamily U)
    {f : X → ℝ} (hf : Integrable f μ) (hz : Centered μ U f)
    (hl : ∃ L : ℝ, ∀ᵐ x ∂μ, |f x| ≤ L) {A : Set X} (ha : MeasurableSet A)
    {i j : Position} (hij : i ≠ j) :
    Tendsto (fun k => (weights k).mean fun p => pairEnergy T A f (i.quot j p) U)
      five (𝓝 0) := by
  let d := square hc.1 μ
  obtain ⟨b,hb⟩ := bounded_rep hf hl
  have hv : Centered μ U (⇑b.v) := fun B hB =>
    (integral_congr_ae (ae_restrict_of_ae hb)).trans (hz B hB)
  have ht := six_ratios d hc.2.1 b hs hc hv hij
  let v := tensor d (flag ha) (event μ ha)
  have hh : Tendsto (fun k => ⟪meanTensor d hc.2.1 b (weights k) (i.quot j),v⟫_ℝ)
      five (𝓝 ⟪(0 : Lp ℝ 2 d.law),v⟫_ℝ) := ht.inner (tendsto_const_nhds (x := v))
  rw [inner_zero_left] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  rw [meanTensor,Unitary.inner_avg]
  exact (weights k).mean_congr fun p _ => energy_tensor d hc.2.1 b hb ha _

end RelativeSquare
end Pythagorean

