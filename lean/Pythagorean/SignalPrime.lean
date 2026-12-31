import Pythagorean.SignalDistance

/-!
# The covariance of a phase with a divisibility test
-/

noncomputable section

namespace Pythagorean.Signal.Data

open Filter Real Finset PrimeScale Concentration
open scoped Topology

variable {ι : Type} (d : Signal.Data ι) (t : ℝ) (L : ℂ →L[ℝ] ℝ)
    {p : ℕ} (hp : p.Prime) (hg : p ∉ d.bad)

def deviation (p : ℕ) := (d.χ (posNat p):ℂ) * d.value (t-log p) - d.value t

include hp hg in
theorem tilt (i : ι) :
    mean (d.length t i) (fun n => flag (p ∣ n) * L (d.v i n)) =
      1/(p:ℝ) * L ((d.η i (posNat p):ℂ) * d.sample (t-log p) i) := by
  have he : (d.η i (posNat p):ℂ) * d.sample (t-log p) i =
      average (d.length (t-log p) i) (fun n => d.v i (p*n)) := by
    rw [sample,average,average,← mul_div_assoc,mul_sum]
    exact congrArg (· / (d.length (t-log p) i:ℂ))
      (sum_congr rfl (fun n hn => (d.mult p hp hg i n (mem_Icc.mp hn).1).symm))
  rw [he,project_average,mean_multiple (d.pos t i) hp.pos,d.toData.shift t hp.pos]

include hp hg in
theorem deviation_limit :
    Tendsto (fun i => mean (d.length t i) (fun n => centered p n * L (d.v i n))) d.P
      (𝓝 (1/(p:ℝ) * L (d.deviation t p))) := by
  have h := ((L.continuous.tendsto _).comp
    (((d.phase p hp hg).mul (d.converges (t-log p))).sub (d.converges t))).const_mul (1/(p:ℝ))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp only [Function.comp_apply,centered,sub_mul,mean_sub,mean_mul,
    d.tilt t L hp hg,map_sub,mul_sub]
  rw [sample d t,project_average]

end Pythagorean.Signal.Data

