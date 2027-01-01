import Pythagorean.JointFixed

/-!
# Real and imaginary parts of the conditional scalar test
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Sieve Successive Spectrum Concentration
open scoped Topology ComplexConjugate

def component (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem component_bound (b : Bool) (z : Circle) : |component b z| ≤ 1 := by
  rw [← Circle.norm_coe z]
  cases b
  · exact Complex.abs_re_le_norm _
  exact Complex.abs_im_le_norm _

def scalePart (b : Bool) : ℂ := if b then 2*Complex.I else 2
def signPart (b : Bool) : ℂ := if b then -1 else 1

theorem component_identity (b : Bool) (z : ℂ) :
    scalePart b * (component b z:ℂ) = z + signPart b * conj z := by
  cases b <;> apply Complex.ext <;>
    simp [scalePart,component,signPart,Complex.mul_re,Complex.mul_im] <;> ring

theorem component_mean {I : Type} [Fintype I] (b : Bool) (f g : I → ℂ) :
    ‖cmean (fun y => (component b (f y):ℂ) * g y)‖ ≤
      ‖cmean (fun y => f y * g y)‖ + ‖cmean (fun y => conj (f y) * g y)‖ := by
  have he : scalePart b * cmean (fun y => (component b (f y):ℂ) * g y) =
      cmean (fun y => f y * g y) + signPart b * cmean (fun y => conj (f y) * g y) := by
    rw [← mean_mul,← mean_mul (signPart b)]
    simp only [← mul_assoc,component_identity,add_mul,cmean,Finset.sum_add_distrib,add_div]
  have h := (congrArg norm he).le.trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,show ‖scalePart b‖ = 2 by cases b <;> simp [scalePart,norm_mul],
    show ‖signPart b‖ = 1 by cases b <;> simp [signPart],one_mul] at h
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) h

def part (γ : D →* Circle) (b : Bool) (i : Five) (x : Sample i) : ℝ :=
  component b (γ (s i x))

theorem component_conditional (hs : Cube.Structure) (γ : D →* Circle)
    (b : Bool) {ψ : D →* Circle} (hn : ¬LocalCharacter ψ) :
    Tendsto (fun i => avg fun x => ‖cmean fun y =>
      (part γ b i (refresh i x y):ℂ) * ψ (t i (refresh i x y))‖) five (𝓝 0) := by
  have hh := (hs.joint_conditional γ hn).add (hs.joint_conditional γ⁻¹ hn)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => avg_nonneg fun _ => norm_nonneg _) fun i => ?_
  rw [conditional,conditional,← avg_add]
  apply avg_mono
  intro x
  simp only [test,MonoidHom.inv_apply,Circle.coe_inv_eq_conj]
  exact component_mean b (fun y => (γ (s i (refresh i x y)):ℂ))
    (fun y => (ψ (t i (refresh i x y)):ℂ))

end Pythagorean.Joint

