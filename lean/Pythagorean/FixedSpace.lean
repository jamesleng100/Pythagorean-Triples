import Pythagorean.AverageEnergy

/-!
# The fixed vectors form a closed linear space
-/

noncomputable section

namespace Pythagorean.Spectrum.Unitary

open Filter Pythagorean.Spectrum.Polynomial
open scoped Topology

variable {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Unitary V}
  {u : ι → Weights} {F : Filter ι} {r : Param → D} {v g : V}

theorem Fixed.sub (hv : S.Fixed u F r v) (hg : S.Fixed u F r g) :
    S.Fixed u F r (v-g) := by
  unfold Fixed at *
  exact (hv.sub hg).congr' (Eventually.of_forall fun i =>
    ((average (u i) r).apply_difference S v g).symm)

theorem Fixed.smul (hv : S.Fixed u F r v) (a : ℝ) :
    S.Fixed u F r (a • v) := by
  unfold Fixed at *
  refine (hv.const_smul a).congr' (Eventually.of_forall fun i => ?_)
  simp only [avg,Polynomial.apply,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem fixed_of_invariant (h : ∀ q, S.T q v = v) :
    S.Fixed u F r v := by
  apply (S.fixed_iff_energy v).mpr
  simp only [energy,h,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Weights.mean_const]
  exact tendsto_const_nhds

theorem Fixed.closed {f : ℕ → V} (hf : ∀ n, S.Fixed u F r (f n))
    (ht : Tendsto f atTop (𝓝 v)) : S.Fixed u F r v := by
  rw [Fixed,Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht (ε/3) he).exists
  filter_upwards [Metric.tendsto_nhds.mp (hf n) (ε/3) he] with i hi
  have ha : dist (S.avg (u i) r v) (S.avg (u i) r (f n)) ≤ dist v (f n) := by
    rw [dist_eq_norm,dist_eq_norm]
    exact difference_bound _ _ _ _ _
  have hb := dist_triangle (S.avg (u i) r v) (S.avg (u i) r (f n)) v
  have hc := dist_triangle (S.avg (u i) r (f n)) (f n) v
  rw [dist_comm v] at ha
  linarith

end Pythagorean.Spectrum.Unitary
