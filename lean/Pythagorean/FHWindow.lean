import Pythagorean.FHSlope
import Pythagorean.FHMajor
import Pythagorean.FHFiltered

/-!
# Fejér kernels along a scale that absorb every fixed denominator
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Fejer Scale

structure Window (S : Scale) where
  Q : ℕ → ℕ
  W : ℕ → ℕ
  nz : ∀ i, (Q i:S.G i) ≠ 0
  size : ∀ i, 2*W i ≤ S.M i
  pos : ∀ i, 0 < W i
  multiple : ∀ r : ℕ, 0 < r → ∀ᶠ i in S.U, r ∣ Q i
  narrow : Tendsto (fun i => (Q i:ℝ)/W i) S.U (𝓝 0)

namespace Window

variable {S : Scale} (A : Window S)

def K : S.Arr := fun i => weight (A.Q i) (A.W i)

theorem probability : Probability A.K :=
  fun i => unit_norm (A.nz i) (A.size i) (A.pos i)

theorem captures {a : S.Vec} {r C : ℕ} (hr : 0 < r)
    (ha : ∀ᶠ i in S.U, Fejer.length ((r:S.G i)*a i) ≤ C) :
    Tendsto (fun i => 1 - Fejer.fourier (A.K i) (a i)) S.U (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := A.narrow.mul_const (C:ℝ)
  rw [zero_mul] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [A.multiple r hr,ha] with i hq hi
  apply (slope (A.nz i) (A.size i) (A.pos i) (a i)).trans
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  obtain ⟨b,hb⟩ := hq
  have hl : Fejer.length ((A.Q i:S.G i)*a i) ≤ A.Q i * C := by
    have he : (A.Q i:S.G i)*a i = (b:S.G i)*((r:S.G i)*a i) := by
      rw [hb,Nat.cast_mul,mul_comm (r:S.G i),mul_assoc]
    rw [he]
    exact (length_mul _ _).trans (Nat.mul_le_mul (by
      rw [hb]; exact Nat.le_mul_of_pos_left _ hr) hi)
  exact_mod_cast hl

theorem response {N : ℕ → ℕ} {f : ℕ → ℕ → ℂ} (hN : ∀ i, N i ≤ S.M i)
    (hf : ∀ i, Multiplicative (f i)) (a : S.Vec) :
    Silent (half (segment S N f - filtered A.K (segment S N f)) * Scale.val (tone a)) := by
  let u := segment S N f
  have he (i : ℕ) : cmean ((half (u - filtered A.K u) * Scale.val (tone a)) i) =
      (2:ℂ)⁻¹ * ((1-Fejer.fourier (A.K i) (a i)) * Fejer.fourier (u i) (a i)) := by
    have hj (x : S.G i) : (half (u - filtered A.K u) * Scale.val (tone a)) i x =
        (2:ℂ)⁻¹ * (u i x * Fejer.wave (a i) x - conv (A.K i) (u i) x * Fejer.wave (a i) x) := by
      change (2:ℂ)⁻¹ * (u i x - conv (A.K i) (u i) x) * Fejer.wave (a i) x = _
      ring
    rw [funext hj,Sieve.mean_mul,Sieve.mean_sub,sub_mul,one_mul,← conv_fourier]
    rfl
  change Silent (half (u - filtered A.K u) * Scale.val (tone a))
  simp only [Silent,he]
  suffices ht : Tendsto (fun i => (1-Fejer.fourier (A.K i) (a i))*Fejer.fourier (u i) (a i)) S.U (𝓝 0) by
    simpa only [mul_zero] using ht.const_mul (2:ℂ)⁻¹
  by_cases hu : Silent (u * Scale.val (tone a))
  · have h₀ : Tendsto (fun i => Fejer.fourier (u i) (a i)) S.U (𝓝 0) := hu
    have ht := (tendsto_zero_iff_norm_tendsto_zero.mp h₀).const_mul (2:ℝ)
    rw [mul_zero] at ht
    refine squeeze_zero_norm (fun i => ?_) ht
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (norm_one (α := ℂ)).le
      (multiplier_norm (A.nz i) (A.size i) (A.pos i) (a i))).trans_eq (by norm_num))
  obtain ⟨r,C,hr,hc⟩ := frequency hN hf hu
  refine squeeze_zero_norm (fun i => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp (A.captures hr hc))
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine Sieve.mean_bound (fun x => ?_)
  rw [norm_mul,Fejer.wave_norm,mul_one]
  exact cut_bound (hf i).disk x

end Window

end Pythagorean.Cube.FH

