import Pythagorean.JointNoise

/-!
# The conditional second-leg error vanishes in every real orthogonal action
-/

noncomputable section

namespace Pythagorean.Joint

open Filter Sieve Successive Spectrum Concentration Spectrum.Polynomial
open scoped Topology

variable (γ : D →* Circle) (b : Bool) {ω : Ω}

theorem local_noise (hl : LocalCharacter (phase ω)) :
    Tendsto (fun i => avg fun x => ‖(noise γ b i x).symbol ω‖) five (𝓝 0) := by
  have hh := (local_second hl).add (((local_limit hl).sub_const 1).norm)
  rw [sub_self,norm_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => avg_nonneg fun _ => norm_nonneg _) fun i => ?_
  let f := fun x => ‖value (t i x) ω - 1‖
  let B := ‖(average (weights i) legTwo).symbol ω - 1‖
  have hu (x : Sample i) : ‖(noise γ b i x).symbol ω‖ ≤
      avg (fun y => f (refresh i x y)) + B := by
    rw [noise_symbol,← avg_const (I := Sample i) B,← avg_add]
    refine (Cube.norm_mean _).trans (avg_mono fun y => ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (signed_bound γ b i x y)).trans ?_
    exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans_eq
      (congrArg (f (refresh i x y) + ·) (norm_sub_rev _ _))
  refine (avg_mono hu).trans_eq ?_
  rw [avg_add,avg_const,refresh_avg]
  rfl

theorem nonlocal_noise (hs : Cube.Structure) (hn : ¬LocalCharacter (phase ω)) :
    Tendsto (fun i => avg fun x => ‖(noise γ b i x).symbol ω‖) five (𝓝 0) := by
  have hh := (component_conditional hs γ b hn).add (hs.scalar_cancellation ω hn).norm
  rw [norm_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => avg_nonneg fun _ => norm_nonneg _) fun i => ?_
  rw [← avg_const (I := Sample i) ‖(average (weights i) legTwo).symbol ω‖,← avg_add]
  refine avg_mono fun x => ?_
  rw [noise_symbol]
  simp only [mul_sub,mean_sub,Cube.mean_mul_right]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mean_bound (signed_bound γ b i x))

theorem noise_limit (hs : Cube.Structure)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Spectrum.Unitary V) (v : V) :
    Tendsto (fun i => avg fun x => ‖(noise γ b i x).apply S v‖) five (𝓝 0) := by
  refine lift_family S v (noise γ b) (noise_bound γ b) fun ω => ?_
  by_cases hl : LocalCharacter (phase ω)
  · exact local_noise γ b hl
  exact nonlocal_noise γ b hs hl

end Pythagorean.Joint

