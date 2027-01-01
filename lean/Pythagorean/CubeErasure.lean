import Pythagorean.CubeStrip

/-!
# Erasing one multiplicative phase at the cost of a strip

After erasure the new factor is the indicator of an interval on a
residue class. The family of possible strips is independent of the
character, the other bounded inputs and the size of the box.
-/

noncomputable section

namespace Pythagorean.Cube

open Gaussian Sieve Finset Filter
open scoped Classical

variable {I : Type} {M N : ℕ} {a : Lattice} {s : Finset I} {v : I → Lattice}
    {δ : ℝ} {f : I → ℤ → ℂ}

theorem strip_error [Fact M.Prime] (ha : ¬ axial a) (hd : 0 < δ)
    (ht : ∀ i ∈ s, det a (v i) ≠ 0) (hf : ∀ i ∈ s, ∀ t, ‖f i t‖ ≤ 1)
    (h : budget a s v * (N+1) < M) (hm : M ≤ 2 * budget a s v * (N+1))
    (χ : D →* Circle) (φ : ZMod M → ℂ)
    (he : moment (2+s.card) (pad (2*N) M χ - φ) ≤
      (δ/2 / (2*(budget a s v:ℝ))^2)^(2^(2+s.card+1))) :
    ‖corr a s v N χ f -
      ∑ z ∈ Gaussian.box N, φ (project M a (reduce M z)) * ∏ i ∈ s, f i (dot (v i) z)‖
      ≤ δ/2 * scale N := by
  have hc : 0 < budget a s v := lt_of_lt_of_le (by positivity : 0 < 5 + 2*size a)
    (budget_base a s v)
  obtain ⟨hw,hw',hn⟩ := budget_bounds h
  obtain ⟨w,hw''⟩ := (direct ha).right_inverse hw
  have hg := ((direct ha).fence_factors hw N).mul (lift_factors h ht hf)
  let g := (direct ha).fence (M := M) N * liftForms M s v f
  let F := fun x => (pad (2*N) M χ - φ) (project M a x) * g x
  have heq : corr a s v N χ f -
      (∑ z ∈ Gaussian.box N, φ (project M a (reduce M z)) * ∏ i ∈ s, f i (dot (v i) z)) =
      ∑ x, F x := by
    unfold F g
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    rw [strip_transfer ha h,strip_transfer ha h]
    refine congrArg (· - _) (sum_congr rfl (fun z hz => ?_))
    rw [pad_clip (by omega : 2*(2*N) < M),project_back a hw' hz]
  rw [heq]
  by_contra! hh
  have hx := (von_neumann hw'' hg (pad (2*N) M χ - φ)).trans he
  have hp : 0 < δ/2 / (2*(budget a s v:ℝ))^2 := by positivity
  have hlt : δ/2 / (2*(budget a s v:ℝ))^2 < ‖cmean F‖ := by
    have hM : 0 < M := (Fact.out : M.Prime).pos
    rw [plane_norm,lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)]
    have hu : (M:ℝ) ≤ 2*(budget a s v:ℝ)*((N:ℝ)+1) := by exact_mod_cast hm
    refine lt_of_le_of_lt ?_ hh
    calc
      _ ≤ δ/2 / (2*(budget a s v:ℝ))^2 * (2*(budget a s v:ℝ)*((N:ℝ)+1))^2 := by gcongr
      _ = _ := by
        rw [mul_pow (2*(budget a s v:ℝ)) ((N:ℝ)+1),← mul_assoc,div_mul_cancel₀ _ (by positivity),scale]
  exact hx.not_gt (pow_lt_pow_left₀ hlt hp.le (by positivity))

theorem Structure.strip_detect (h : Structure) (ha : ¬ axial a)
    (s : Finset I) (v : I → Lattice) (ht : ∀ i ∈ s, det a (v i) ≠ 0)
    (hd : 0 < δ) :
    ∃ (Q b : ℕ) (α : ℝ), 0 < Q ∧ 0 < b ∧ 0 < α ∧
      ∀ᶠ N : ℕ in atTop, ∀ (χ : D →* Circle) (f : I → ℤ → ℂ),
        (∀ i ∈ s, ∀ t, ‖f i t‖ ≤ 1) → δ * scale N ≤ ‖corr a s v N χ f‖ →
        ∃ r : Cells Q b, α * scale N ≤ ‖∑ z ∈ (Gaussian.box N).filter
          (fun z => strip a N r (dot a z)), ∏ i ∈ s, f i (dot (v i) z)‖ := by
  let C := budget a s v
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < 5 + 2*size a) (budget_base a s v)
  obtain ⟨Q,R,hQ,hR,hN⟩ := h (4*C) (2+s.card) (by omega)
    (δ/2 / (2*(C:ℝ))^2) (by positivity)
  obtain ⟨b,α,hb,hα,he⟩ := kernel_choices Q hR (by positivity : 0 < δ/8)
  refine ⟨Q,b,α,hQ,hb,hα,?_⟩
  have htN : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; exact Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  filter_upwards [htN.eventually hN,eventually_gt_atTop 0] with N hN' hn
  intro χ f hf hh
  obtain ⟨M,hM,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (C*(N+1)) (by positivity)
  rw [← Nat.mul_assoc] at h₂
  letI : Fact M.Prime := ⟨hM⟩
  have h₃ : M ≤ 4*C*(2*N) := by
    refine h₂.trans ?_
    nlinarith
  obtain ⟨_,_,hm⟩ := budget_bounds h₁
  obtain ⟨K,hK,he'⟩ := hN' M (by omega) h₃
  have hx := strip_error ha hd ht hf h₁ h₂ χ _ (he' χ)
  have hD : diameter a N < M := by
    have hc' : 5 + 2*size a ≤ C := budget_base a s v
    unfold diameter
    nlinarith
  by_contra! hs
  have hg (z : Lattice) (_ : z ∈ Gaussian.box N) : ‖∏ i ∈ s, f i (dot (v i) z)‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun i hi => hf i hi _)
  have hv := strip_estimate hK hQ hR.le hb hD (by omega) χ hg (fun r => (hs r).le)
  have hu : Fintype.card (Cells Q b) * R * α + 4*(R/b) < δ/2 := by
    linarith only [he,hd,show 0 ≤ (Fintype.card (Cells Q b):ℝ) * R * α by positivity]
  have hl := hh.trans ((norm_le_norm_sub_add _ _).trans (add_le_add hx hv))
  linarith only [hl,mul_lt_mul_of_pos_right hu (scale_pos N)]

end Pythagorean.Cube

