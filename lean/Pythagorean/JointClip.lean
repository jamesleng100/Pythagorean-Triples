import Pythagorean.CubeWindow
import Pythagorean.SignalProgression

/-!
# Cancellation for any comparable cutoff on an oblique designated form
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Filter Finset
open scoped Topology Classical

variable {a : Lattice} {I : Type} {N M n : ℕ} {s : Finset I} {v : I → Lattice}

def clipped (a : Lattice) (s : Finset I) (v : I → Lattice) (N n : ℕ)
    (χ : D →* Circle) (f : I → ℤ → ℂ) :=
  ∑ z ∈ Gaussian.box N, clip n χ (dot a z) * ∏ i ∈ s, f i (dot (v i) z)

theorem clip_transfer [Fact M.Prime] (ha : ¬ axial a)
    (h : budget a s v * (N+1) < M) (hn : n ≤ 2*N) (χ : D →* Circle) (f : I → ℤ → ℂ) :
    clipped a s v N n χ f =
    ∑ x : Plane M, pad n M χ (project M a x) *
      (((direct ha).fence (M := M) N * liftForms M s v f) x) := by
  obtain ⟨_,hw,hm⟩ := budget_bounds h
  rw [strip_transfer ha h,clipped]
  refine sum_congr rfl (fun z hz => ?_)
  rw [pad_clip (show 2*n < M by omega),project_back a hw hz]

theorem Structure.variable_clip (hs : Structure) (ha : ¬ axial a)
    (ht : ∀ i ∈ s, det a (v i) ≠ 0) (χ : D →* Circle) (hχ : ¬ Pretends χ)
    (J : ℕ → ℕ) {B : ℕ} (hl : ∀ᶠ N : ℕ in atTop, J N ≤ 2*N ∧ N+1 ≤ B*J N)
    (f : ℕ → I → ℤ → ℂ) (hf : ∀ N, ∀ i ∈ s, ∀ t, ‖f N i t‖ ≤ 1) :
    Tendsto (fun N => clipped a s v N (J N) χ (f N) / (scale N:ℂ)) atTop (𝓝 0) := by
  have hj : Tendsto J atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [hl,eventually_ge_atTop (B*n)] with N h₁ h₂
    by_contra! he
    exact (not_lt.mpr (Nat.mul_le_mul_left B he.le)) ((Nat.lt_succ_of_le h₂).trans_le h₁.2)
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  let C := budget a s v
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < 5 + 2*size a) (budget_base a s v)
  obtain ⟨Q,b,α,hQ,_,hα,he⟩ := hs.detect (2*C*B) (2+s.card) (by omega)
    (by positivity : 0 < δ / (2*(C:ℝ))^2)
  filter_upwards [hl,hj.eventually he,hj.eventually
    (Signal.residue_means.chunks χ hχ hQ b hα)] with N hn hN hu
  obtain ⟨M,hM,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (C*(N+1)) (by positivity)
  rw [← Nat.mul_assoc] at h₂
  letI : Fact M.Prime := ⟨hM⟩
  obtain ⟨hw,_,hm⟩ := budget_bounds (w := a) (s := s) (v := v) h₁
  obtain ⟨w,hw'⟩ := (direct ha).right_inverse hw
  have hfg := ((direct ha).fence_factors hw N).mul (lift_factors h₁ ht (hf N))
  have hb : M ≤ 2*C*B*J N := by
    rw [mul_assoc (2*C)]
    exact h₂.trans (Nat.mul_le_mul_left _ hn.2)
  have hJ : J N < M := by omega
  rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos N),
    div_lt_iff₀ (scale_pos N),clip_transfer ha h₁ hn.1]
  by_contra! hh
  obtain ⟨r,hr⟩ := hN M hJ hb (Plane M) (project M a) w hw' _ hfg χ
    (plane_lower hc hd h₂ hh)
  exact hr.not_gt ((hu r).trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ.le) hα.le))

end Pythagorean.Cube

