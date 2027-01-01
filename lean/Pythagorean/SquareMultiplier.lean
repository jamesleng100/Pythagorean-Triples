import Pythagorean.JointPullback

/-!
# Bounded real vectors and multiplication on L²
-/

noncomputable section

namespace Pythagorean.RelativeSquare

open Filter MeasureTheory Spectrum

structure Test {X : Type} [MeasurableSpace X] (μ : Measure X) where
  v : Lp ℝ 2 μ
  bound : ℝ
  positive : 0 < bound
  bounded : ∀ᵐ x ∂μ, |v x| ≤ bound

namespace Test

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  (b : Test μ)

def act (S : Action μ) (q : D) : Test μ where
  v := S.koopman.T q b.v
  bound := b.bound
  positive := b.positive
  bounded := by
    filter_upwards [S.koopman_apply q b.v,(S.preserves q).quasiMeasurePreserving.ae b.bounded]
      with x hx hy
    rw [hx]
    exact hy

theorem act_apply (S : Action μ) (q : D) :
    ⇑(b.act S q).v =ᵐ[μ] b.v ∘ S.T q := S.koopman_apply _ _

def lift {π : Y → X} (hp : MeasurePreserving π ν μ) : Test ν where
  v := Joint.pull hp b.v
  bound := b.bound
  positive := b.positive
  bounded := by
    filter_upwards [Joint.pull_apply hp b.v,hp.quasiMeasurePreserving.ae b.bounded] with x hx hy
    rw [hx]
    exact hy

theorem product_mem (f : Lp ℝ 2 μ) : MemLp (fun x => f x * b.v x) 2 μ := by
  refine ((Lp.memLp f).const_mul b.bound).of_le
    ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [b.bounded] with x hx
  rw [norm_mul,norm_mul,Real.norm_eq_abs (b.v x),Real.norm_eq_abs b.bound,
    abs_of_pos b.positive,mul_comm b.bound]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

def times (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := (b.product_mem f).toLp _

theorem times_apply (f : Lp ℝ 2 μ) : ⇑(b.times f) =ᵐ[μ] fun x => f x * b.v x :=
  (b.product_mem f).coeFn_toLp

theorem times_norm (f : Lp ℝ 2 μ) : ‖b.times f‖ ≤ b.bound * ‖f‖ := by
  rw [← abs_of_pos b.positive,← Real.norm_eq_abs,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [b.times_apply f,b.bounded,Lp.coeFn_smul b.bound f] with x hx hy hz
  rw [hx,hz,Pi.smul_apply,norm_smul,norm_mul,Real.norm_eq_abs (b.v x),
    Real.norm_eq_abs b.bound,abs_of_pos b.positive,mul_comm b.bound]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

def multiplication : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := b.times
  map_add' f g := by
    apply Lp.ext
    filter_upwards [b.times_apply (f+g),b.times_apply f,b.times_apply g,Lp.coeFn_add f g,
      Lp.coeFn_add (b.times f) (b.times g)] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₅,h₄,Pi.add_apply,h₂,h₃,add_mul]
  map_smul' c f := by
    change b.times (c • f) = c • b.times f
    apply Lp.ext
    filter_upwards [b.times_apply (c • f),b.times_apply f,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (b.times f)] with x h₁ h₂ h₃ h₄
    simp only [h₁,h₄,h₃,Pi.smul_apply,h₂,smul_eq_mul,mul_assoc]

def multiplier : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  b.multiplication.mkContinuous b.bound b.times_norm

theorem multiplier_norm : ‖b.multiplier‖ ≤ b.bound :=
  b.multiplier.opNorm_le_bound b.positive.le b.times_norm

end Test

end Pythagorean.RelativeSquare

