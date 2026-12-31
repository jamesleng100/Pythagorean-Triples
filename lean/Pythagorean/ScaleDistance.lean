import Pythagorean.ScaleLaw
import Pythagorean.DivisibilityMean

/-!
# Uniform continuity of the masses in the scale parameter
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Filter Real Finset Concentration
open scoped Topology

theorem mean_nested {X Y : ℝ} (hx : 0 < X) (hxy : X ≤ Y)
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (X/Y)*mean X f ≤ mean Y f := by
  have hy := hx.trans_le hxy
  have hh : interval X ⊆ interval Y :=
    Icc_subset_Icc le_rfl (Nat.floor_mono hxy)
  have h := sum_le_sum_of_subset_of_nonneg hh (fun n _ _ => hf n)
  unfold mean
  field_simp
  exact h

namespace Data

variable {ι G : Type} [CommGroup G] (d : Data ι G)

theorem compare {s t : ℝ} (hst : s ≤ t) (v : ι → G) :
    |d.atom s v - d.atom t v| ≤ t-s := by
  have h (i) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
      exp (s-t) * mean (d.length s i) f ≤ mean (d.length t i) f := by
    have hl : d.length s i ≤ d.length t i :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr hst) (d.positive i).le
    have he : exp (s-t) = d.length s i / d.length t i := by
      rw [exp_sub,length,length,mul_div_mul_right _ _ (d.positive i).ne']
    rw [he]
    exact mean_nested (d.pos s i) hl hf
  have h₁ : exp (s-t) * d.atom s v ≤ d.atom t v :=
    le_of_tendsto_of_tendsto ((d.converges s v).const_mul _) (d.converges t v)
      (Eventually.of_forall fun i => h i _ (fun _ => (flag_bounds _).1))
  have hc (r : ℝ) : Tendsto (fun i => mean (d.length r i)
      (fun n => 1 - d.indicator v i n)) d.P (𝓝 (1 - d.atom r v)) := by
    simp only [mean_sub]
    exact (one_limit.comp (d.large r)).sub (d.converges r v)
  have h₂ : exp (s-t) * (1-d.atom s v) ≤ 1-d.atom t v :=
    le_of_tendsto_of_tendsto ((hc s).const_mul _) (hc t)
      (Eventually.of_forall fun i => h i _ (fun _ => sub_nonneg.mpr (flag_bounds _).2))
  have hh := Real.add_one_le_exp (s-t)
  have hu := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hst)
  have hb := d.bounds s v
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) hb.1]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb.2)]

theorem distance (s t : ℝ) (v : ι → G) : |d.atom s v - d.atom t v| ≤ |s-t| := by
  rcases le_total s t with h|h
  · rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h)]
    exact d.compare h v
  rw [abs_sub_comm (d.atom s v),abs_of_nonneg (sub_nonneg.mpr h)]
  exact d.compare h v

theorem continuous_atom (v : ι → G) : Continuous (fun t => d.atom t v) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using d.distance s t v

end Data

end Pythagorean.PrimeScale

