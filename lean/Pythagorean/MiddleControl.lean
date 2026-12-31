import Pythagorean.Stripped
import Pythagorean.BoxWeights
import Pythagorean.WeightedComplex

/-!
# Cancellation for a discrepancy character with a concentrated tail
-/

noncomputable section

namespace Pythagorean.Sieve

open Filter Successive
open scoped Topology Classical

def front (χ : D →* Circle) (Y : ℕ) (a : Param) := χ (legTwo a) / residual χ Y a

theorem Scales.front_identity (s : Scales) (χ : D →* Circle) (z : s.Draw)
    {A B : ℕ} (ho : B ≤ A) {N} (x : Grid.Square N) :
    (front χ s.Y ((s.grid z A B ho).shape x) : ℂ) = s.middle (primeValues χ) z := by
  rw [front,Circle.coe_div]
  have hh := s.ratio_identity z ho x χ
  dsimp only at hh
  rw [hh,mul_div_cancel_right₀ _ (by simp)]

theorem Scales.mean_front (s : Scales) (χ : D →* Circle)
    {J : Type} [Fintype J] [Nonempty J] (A : J → ℕ) (B : ℕ) (h : ∀ j, B ≤ A j) (N : ℕ) :
    (s.law A B h N).complex (fun a => (front χ s.Y a : ℂ)) =
      cmean (s.middle (primeValues χ)) := by
  unfold law Grid.mixture
  rw [Weights.complex_of_empirical,mean_prod]
  simp only [s.front_identity,mean_const]
  rw [mean_prod]
  exact mean_const (I := J) (cmean (s.middle (primeValues χ)))

def cutoff (i : Five) := (levels i.2.1 i.2.2.1 i.2.2.2.1).Y

variable {χ : D →* Circle}

theorem front_zero (h : ManyDiscrepancies (primeValues χ)) :
    Tendsto (fun i => (weights i).complex fun a => (front χ (cutoff i) a:ℂ)) five (𝓝 0) := by
  refine (middle_mean_zero h).congr' (Eventually.of_forall fun i => ?_)
  obtain ⟨l,r,k,y,n⟩ := i
  exact ((levels r k y).mean_front χ (offset l) (l+1) (ordered l) n).symm

def Concentrates (χ : D →* Circle) : Prop :=
  ∃ z : Five → Circle, Tendsto (fun i => (weights i).mean fun a =>
    ‖(residual χ (cutoff i) a : ℂ) - (z i:ℂ)‖) five (𝓝 0)

theorem Concentrates.cancel (h : Concentrates χ) (hu : ManyDiscrepancies (primeValues χ)) :
    Tendsto (fun i => (weights i).complex fun a => (χ (legTwo a):ℂ)) five (𝓝 0) := by
  obtain ⟨z,hz⟩ := h
  let f (i : Five) (a) := (χ (legTwo a):ℂ) - (z i:ℂ) * (front χ (cutoff i) a:ℂ)
  have hf (i a) : ‖f i a‖ = ‖(residual χ (cutoff i) a:ℂ) - (z i:ℂ)‖ := by
    have he : (χ (legTwo a):ℂ) = (residual χ (cutoff i) a:ℂ) * (front χ (cutoff i) a:ℂ) := by
      rw [← Circle.coe_mul,front,mul_comm,div_mul_cancel]
    unfold f
    rw [he,← sub_mul,norm_mul,Circle.norm_coe,mul_one]
  have ht := Weights.mean_vanishes (u := weights) (f := f) (F := five) (by
    simp only [hf]
    exact hz)
  have hm : Tendsto (fun i => (z i:ℂ) *
      (weights i).complex fun a => (front χ (cutoff i) a:ℂ)) five (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul,Circle.norm_coe,one_mul]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (front_zero hu)
  have hx := ht.add hm
  rw [zero_add] at hx
  refine hx.congr' (Eventually.of_forall fun i => ?_)
  simp only [f,Weights.complex_sub,Weights.complex_mul,sub_add_cancel]

end Pythagorean.Sieve
