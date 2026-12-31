import Pythagorean.ScaleDistance
import Pythagorean.ScaleBessel

/-!
# Scalar limits on a logarithmic scale

The sequence may vary with the scale index. Only the phase under
multiplication by each fixed good prime needs to have a limit.
-/

noncomputable section

namespace Pythagorean.Signal

open Filter Finset Concentration
open scoped Topology

def average (X : ℝ) (v : ℕ → ℂ) := (∑ n ∈ PrimeScale.interval X, v n) / (X:ℂ)

theorem average_re (X : ℝ) (v : ℕ → ℂ) :
    (average X v).re = PrimeScale.mean X (fun n => (v n).re) := by
  rw [average,Complex.div_ofReal_re,Complex.re_sum]
  rfl

theorem average_im (X : ℝ) (v : ℕ → ℂ) :
    (average X v).im = PrimeScale.mean X (fun n => (v n).im) := by
  rw [average,Complex.div_ofReal_im,Complex.im_sum]
  rfl

theorem average_bound {X : ℝ} (hx : 0 < X) {v : ℕ → ℂ} (hv : ∀ n, ‖v n‖ ≤ 1) :
    ‖average X v‖ ≤ 1 := by
  rw [average,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  exact (div_le_iff₀ hx).mpr ((norm_sum_le _ _).trans
    ((sum_le_sum (fun n _ => hv n)).trans (by
      simpa [PrimeScale.interval,Nat.card_Icc] using Nat.floor_le hx.le)))

structure Data (ι : Type) extends PrimeScale.Data ι Circle where
  v : ι → ℕ → ℂ
  small : ∀ i n, ‖v i n‖ ≤ 1
  χ : D →* Circle
  bad : Set ℕ
  sparse : Sparse bad
  mult : ∀ p : ℕ, p.Prime → p ∉ bad →
    ∀ i n, 0 < n → v i (p*n) = (η i (posNat p):ℂ) * v i n
  phase : ∀ p : ℕ, p.Prime → p ∉ bad →
    Tendsto (fun i => (η i (posNat p):ℂ)) P (𝓝 (χ (posNat p):ℂ))

namespace Data

variable {ι : Type} (d : Data ι)

def sample (t : ℝ) (i : ι) := average (d.length t i) (d.v i)

theorem sample_limit (t : ℝ) :
    ∃ z ∈ Metric.closedBall (0:ℂ) 1, Tendsto (d.sample t) d.P (𝓝 z) :=
  (isCompact_closedBall _ _).ultrafilter_le_nhds (d.P.map (d.sample t))
    (le_principal_iff.mpr (show ∀ᶠ i in (d.P : Filter ι),
      d.sample t i ∈ Metric.closedBall (0:ℂ) 1 from Eventually.of_forall fun i => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact average_bound (d.pos t i) (d.small i)))

def value (t : ℝ) := (d.sample_limit t).choose

theorem converges (t : ℝ) :
    Tendsto (d.sample t) d.P (𝓝 (d.value t)) := (d.sample_limit t).choose_spec.2

theorem bound (t : ℝ) : ‖d.value t‖ ≤ 1 := by
  simpa only [value,Metric.mem_closedBall,dist_zero_right] using (d.sample_limit t).choose_spec.1

end Data

end Pythagorean.Signal

