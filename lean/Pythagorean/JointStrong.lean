import Pythagorean.JointHaar
import Pythagorean.StrongAverage

/-!
# Strong asymptotic invariance under the first of two rational actions

The two actions are pullbacks along arbitrary homomorphisms into D.
A spectral measure is fixed before taking the five successive limits.
-/

noncomputable section

namespace Pythagorean

open Filter MeasureTheory Sieve Successive Spectrum Spectrum.Polynomial
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Spectrum

theorem polynomial_zero (S : Unitary V) (v : V) (f : Five → Polynomial) {B : ℝ}
    (hb : ∀ i ω, ‖(f i).symbol ω‖ ≤ B)
    (ht : ∀ ω, Tendsto (fun i => (f i).symbol ω) five (𝓝 0)) :
    Tendsto (fun i => (f i).apply S v) five (𝓝 0) := by
  obtain ⟨μ,hμ⟩ := S.spectral_measure v
  let g (i : Five) (ω : Ω) := ‖(f i).symbol ω‖^2
  have hm (i) : Measurable (g i) := (continuous_symbol _).measurable.norm.pow_const _
  have hn (i ω) : 0 ≤ g i ω := sq_nonneg _
  have hu (i ω) : |g i ω| ≤ B^2 := by
    rw [abs_of_nonneg (hn i ω)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb i ω) _
  have hl (ω) : Tendsto (fun i => g i ω) five (𝓝 0) := by
    simpa only [g,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using ((ht ω).norm.pow 2)
  have hh := (fatou_five.dominated (μ := (μ : Measure Ω)) hm hu hn hl).mul_const (‖v‖^2)
  rw [zero_mul] at hh
  apply tendsto_sq_norm_zero
  exact hh.congr' (Eventually.of_forall fun i => (hμ (f i)).symm)

theorem Unitary.avg_sub_avg (S : Unitary V) (v : V) (f g : Param → D)
    (ht : ∀ ω, Tendsto (fun i => (average (weights i) f).symbol ω -
      (average (weights i) g).symbol ω) five (𝓝 0)) :
    Tendsto (fun i => S.avg (weights i) f v - S.avg (weights i) g v) five (𝓝 0) := by
  let h := fun i => (average (weights i) f).sub (average (weights i) g)
  have hu (i ω) : ‖(h i).symbol ω‖ ≤ 2 := by
    unfold h
    rw [symbol_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (symbol_bound _ _ _)
      (symbol_bound _ _ _)).trans_eq (by norm_num))
  have hh := polynomial_zero S v h hu (fun ω => by simp only [h,symbol_sub]; exact ht ω)
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  exact apply_sub _ _ _ _

theorem joint_symbol (w : Weights) (a b : D →* D) (ω : Ω) :
    (average w (fun p => a (legOne p) * b (legTwo p))).symbol ω =
      w.complex (Joint.test ((phase ω).comp a) ((phase ω).comp b)) := by
  simp only [Polynomial.average,symbol,Weights.complex,value,Joint.test,MonoidHom.comp_apply,
    map_mul,Circle.coe_mul]

theorem translate_symbol (w : Weights) (s : Param → D) (q : D) (ω : Ω) :
    (average w (fun p => q * s p)).symbol ω = value q ω * (average w s).symbol ω := by
  simp only [Polynomial.average,symbol,value_mul,Finset.mul_sum,mul_smul_comm]

end Spectrum

theorem Cube.Structure.joint_strong (hs : Cube.Structure)
    (S : Spectrum.Unitary V) (v : V) (a b : D →* D) (q : D) :
    Tendsto (fun i =>
      S.avg (weights i) (fun p => a (legOne p) * b (legTwo p)) v -
      S.avg (weights i) (fun p => a q * (a (legOne p) * b (legTwo p))) v)
      five (𝓝 0) := by
  apply S.avg_sub_avg
  intro ω
  simp only [translate_symbol,joint_symbol]
  by_cases h : (phase ω).comp a = 1
  · have he : value (a q) ω = 1 := by
      change ((phase ω).comp a q : ℂ) = 1
      rw [h,MonoidHom.one_apply,Circle.coe_one]
    simp only [he,one_mul,sub_self]
    exact tendsto_const_nhds
  have ht := hs.joint_zero h ((phase ω).comp b)
  simpa only [mul_zero,sub_zero] using ht.sub (ht.const_mul (value (a q) ω))

end Pythagorean

