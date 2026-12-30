import Pythagorean.Palette
import Pythagorean.Basic

/-!
# Geometry of the phase tuples

The compact coordinate K records all the base data, transported orders and
reference phases. G can be any compact metrizable group of phase tuples.
A small cell in K and a near-identity ratio force closeness of all the
approximants simultaneously.
-/

noncomputable section

namespace Pythagorean.Reference

open Set MeasureTheory Metric

variable {G K : Type*} [CommGroup G]

/-- Dividing by a reference phase with the same twist cancels the twist. -/
theorem twist_cancel (c z w : G) (n : ℕ) :
    (c * z^(n^2)) / (c * w^(n^2)) = (z/w)^(n^2) := by
  rw [div_pow, mul_div_mul_left_eq_div]

/-- Exact phase relation at every sample of the joining. -/
theorem phase_sample (z : G) (p : Param) :
    z^(p.first^2) * z^(p.second^2) = z^(p.third^2) := by
  rw [← pow_add, p.identity]

variable [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MetricSpace K] [CompactSpace K]

theorem phase_geometry {r : ℕ} {Q : K × G → Fin r → ℝ} (hQ : Continuous Q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ x y z : G, x*y = z → dist y z < β → dist x 1 < α) ∧
      ∀ (x y z : G) (k l : K), x*y = z → dist x 1 < α → dist k l < α →
        ∀ i, |Q (k,y) i - Q (l,z) i| ≤ ε := by
  let F : (G × K × G) → Fin r → ℝ := fun u => Q (u.2.1, u.1 * u.2.2)
  have hf : Continuous F := hQ.comp (by fun_prop)
  obtain ⟨α,ha,hα⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf) ε he
  have hg : Continuous (fun w : G × G => w.1 / w.2) := by fun_prop
  obtain ⟨β,hb,hβ⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) α ha
  refine ⟨α, β, ha, hb, ?_, ?_⟩
  · rintro x y z rfl h
    have h' : dist (x*y,y) (y,y) < β := by
      rw [Prod.dist_eq]
      exact max_lt (by simpa [dist_comm] using h) (by simpa using hb)
    simpa using hβ h'
  · rintro x y z k l rfl hx hk i
    have h' : dist ((1:G), k, y) (x,l,y) < α := by
      simp only [Prod.dist_eq, max_lt_iff, dist_self]
      exact ⟨by rwa [dist_comm], hk, ha⟩
    have e := (dist_pi_lt_iff he).mp (hα h') i
    simpa [F, Real.dist_eq] using e.le

/-- Positive mass survives restriction to a cell of arbitrarily small diameter. -/
theorem positive_cell {V : Type*} [MeasurableSpace V] {ν : Measure V} {B : Set V}
    (hb : 0 < ν B) (k : V → K) {α : ℝ} (ha : 0 < α) :
    ∃ A : Set K, IsOpen A ∧ 0 < ν (B ∩ k ⁻¹' A) ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y < α := by
  have hr : 0 < α/2 := half_pos ha
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x : K => ball x (α/2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  obtain ⟨i,hi⟩ := positive_piece hb (fun i : s => k ⁻¹' ball i.val (α/2)) (by
    filter_upwards with v _
    obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (hs (mem_univ (k v)))
    exact ⟨⟨x,hx⟩, hv⟩)
  refine ⟨ball i.val (α/2), isOpen_ball, hi, ?_⟩
  intro x hx y hy
  have hy' := mem_ball.mp hy
  rw [dist_comm] at hy'
  linarith [mem_ball.mp hx, dist_triangle x i.val y]

end Pythagorean.Reference

