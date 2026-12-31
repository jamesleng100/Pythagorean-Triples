import Pythagorean.IntervalMean
import Pythagorean.Action

/-!
# Limits of the masses of moving atoms at logarithmic scales
-/

noncomputable section

namespace Pythagorean.PrimeScale

open Filter Real Concentration Set
open scoped Topology

structure Data (ι G : Type) [CommGroup G] where
  P : Ultrafilter ι
  N : ι → ℝ
  positive : ∀ i, 0 < N i
  unbounded : Tendsto N P atTop
  η : ι → D →* G

namespace Data

variable {ι G : Type} [CommGroup G] (d : Data ι G)

def length (t : ℝ) (i : ι) := exp t * d.N i

theorem pos (t : ℝ) (i : ι) : 0 < d.length t i := mul_pos (exp_pos _) (d.positive i)

theorem large (t : ℝ) : Tendsto (d.length t) d.P atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [d.unbounded.eventually (eventually_ge_atTop (a / exp t))] with i hi
  exact (div_le_iff₀' (exp_pos _)).mp hi

theorem shift (t : ℝ) {p : ℕ} (hp : 0 < p) (i : ι) :
    d.length (t-log p) i = d.length t i / p := by
  rw [length,length,exp_sub,exp_log (by positivity),div_mul_eq_mul_div]

def label (i : ι) (n : ℕ) := d.η i (posNat n)

def indicator (v : ι → G) (i : ι) (n : ℕ) := flag (d.label i n = v i)

def mass (t : ℝ) (v : ι → G) (i : ι) := mean (d.length t i) (d.indicator v i)

theorem atom_limit (t : ℝ) (v : ι → G) :
    ∃ a ∈ Icc (0:ℝ) 1, Tendsto (d.mass t v) d.P (𝓝 a) :=
  isCompact_Icc.ultrafilter_le_nhds (d.P.map (d.mass t v))
    (le_principal_iff.mpr (show ∀ᶠ i in (d.P : Filter ι), d.mass t v i ∈ Icc (0:ℝ) 1 from
      Eventually.of_forall fun i => mean_bounds (d.pos _ _) (fun _ => flag_bounds _)))

def atom (t : ℝ) (v : ι → G) := (d.atom_limit t v).choose

theorem converges (t : ℝ) (v : ι → G) :
    Tendsto (d.mass t v) d.P (𝓝 (d.atom t v)) := (d.atom_limit t v).choose_spec.2

theorem bounds (t : ℝ) (v : ι → G) : d.atom t v ∈ Icc (0:ℝ) 1 :=
  (d.atom_limit t v).choose_spec.1

end Data

end Pythagorean.PrimeScale

