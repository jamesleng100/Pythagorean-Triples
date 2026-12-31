import Pythagorean.VectorSpectrum
import Pythagorean.PairSymbol
import Pythagorean.AverageEnergy

/-!
# Strong convergence from a zero-one scalar limit

The spectral measure is chosen separately for each vector. The same
measure works for all finite polynomials, including products.
-/

noncomputable section

namespace Pythagorean.Spectrum

open Filter Pythagorean.Spectrum.Polynomial
open scoped Topology

theorem tendsto_sq_norm_zero {I V : Type} [NormedAddCommGroup V]
    {F : Filter I} {f : I → V} (h : Tendsto (fun i => ‖f i‖^2) F (𝓝 0)) :
    Tendsto f F (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using h.sqrt

namespace Unitary

variable {ι V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Unitary V)
  {u : ι → Weights} {F : Filter ι} {r : Param → D}

theorem strong_limit [CompleteSpace V] [F.NeBot] (h : ScalarLimit u F r) (v : V) :
    ∃ g, Tendsto (fun i => S.avg (u i) r v) F (𝓝 g) := by
  obtain ⟨μ,hμ⟩ := S.spectral_measure v
  apply cauchy_map_iff_exists_tendsto.mp
  refine (IsUniformAddGroup.cauchy_map_iff_tendsto _ _).mpr ⟨inferInstance,?_⟩
  apply tendsto_sq_norm_zero
  have hh := (h.cauchy μ).mul_const (‖v‖^2)
  rw [zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [← hμ,apply_sub,avg]

theorem idempotent_limit (h : ScalarLimit u F r) (v : V) :
    Tendsto (fun i => S.avg (u i) r (S.avg (u i) r v) - S.avg (u i) r v) F (𝓝 0) := by
  obtain ⟨μ,hμ⟩ := S.spectral_measure v
  apply tendsto_sq_norm_zero
  have hh := (h.idempotent μ).mul_const (‖v‖^2)
  rw [zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  simp only [← hμ,apply_sub,apply_mul,avg]

theorem fixed_limit (h : ScalarLimit u F r) {v g : V}
    (hg : Tendsto (fun i => S.avg (u i) r v) F (𝓝 g)) : S.Fixed u F r g := by
  have hh : Tendsto (fun i => S.avg (u i) r g - S.avg (u i) r (S.avg (u i) r v))
      F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := ((tendsto_const_nhds (x := g)).sub hg).norm
    rw [sub_self,norm_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun i => difference_bound S (u i) r g _)
  have hx := (hh.add (S.idempotent_limit h v)).add hg
  rw [zero_add,zero_add] at hx
  refine hx.congr' (Eventually.of_forall fun i => ?_)
  simp only [sub_add_sub_cancel,sub_add_cancel]

end Unitary

end Pythagorean.Spectrum
