import Pythagorean.FHOff

/-!
# Kátai's criterion with varying functions, varying intervals and coprime multiplicativity
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

theorem sample_primes {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset ℕ, 1 < mass s ∧ 2 < δ^2*mass s ∧
      (∀ p ∈ s, Nat.Prime p ∧ 2/(p:ℝ) ≤ δ) := by
  obtain ⟨Y,hY⟩ := exists_nat_gt (2/δ)
  obtain ⟨j,hj⟩ := exists_nat_gt (2*max 1 (2/δ^2))
  obtain ⟨s,hm,hs⟩ := primes_after Y j
  have hl : max 1 (2/δ^2) < mass s := lt_of_lt_of_le (by linarith only [hj]) hm
  refine ⟨s,(max_lt_iff.mp hl).1,(div_lt_iff₀' (by positivity : 0 < δ^2)).mp
    (max_lt_iff.mp hl).2,?_⟩
  intro p hp
  obtain ⟨hpr,hyp⟩ := hs p hp
  have ht := hY.trans (Nat.cast_lt.mpr (show Y < p from hyp))
  refine ⟨hpr,(div_le_iff₀' (Nat.cast_pos.mpr hpr.pos : (0:ℝ) < p)).mpr ?_⟩
  exact ((div_lt_iff₀ hd).mp ht).le

private theorem small {a δ H : ℝ} (ha : a^2 ≤ 2*H) (hd : 0 < δ)
    (hh : 1 < H) (hc : 2 < δ^2*H) : a ≤ δ*H := by
  have hp : 0 < H := by linarith
  have ht : a^2 ≤ (δ*H)^2 := by
    rw [mul_pow,sq H,← mul_assoc]
    exact ha.trans (mul_le_mul_of_nonneg_right hc.le hp.le)
  exact le_of_sq_le_sq ht (by positivity)

theorem katai {S : Scale} {N : ℕ → ℕ} {f g : ℕ → ℕ → ℂ}
    (hN : ∀ i, N i ≤ S.M i) (hf : ∀ i, Multiplicative (f i))
    (hg : ∀ i, Bounded (g i)) (h : Separated S N g) :
    Tendsto (fun i => part (S.M i) (N i) (fun n => f i n * g i n)) S.U (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  by_contra hn
  obtain ⟨ε,he,he'⟩ := Scale.persistent (fun _ => norm_nonneg _) hn
  let δ := ε/4
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hm,hc,hs⟩ := sample_primes hd
  have hp (p) (ha : p ∈ s) := (hs p ha).1
  have hm' : 0 < mass s := zero_lt_one.trans hm
  have h₁ := S.grows.eventually (eventually_ge_atTop (2*s.card))
  have h₂ := h.energy hN (fun i => (hf i).bound) hg hp
  obtain ⟨i,hi,hi₁,hi₂⟩ := (he'.and (h₁.and h₂)).exists
  let u := part (S.M i) (N i) (fun n => f i n * g i n)
  let v := ∑ p ∈ s, part (S.M i) (N i/p) (fun n => f i (p*n)*g i (p*n))
  let w := part (S.M i) (S.M i) (fun n => f i n *
      ∑ p ∈ s, term (N i) (f i) (g i) p n)
  have hv : ‖(mass s:ℂ)*u-v‖ ≤ δ*mass s :=
    small (divisor_error (S.prime i).pos (hN i) hp (divisor_variance hp hi₁) ((hf i).bound.mul (hg i))) hd hm hc
  have hw : ‖v-w‖ ≤ δ*mass s := prime_replacement (S.prime i).pos (hN i) hs (hf i) (hg i)
  have ht : ‖w‖ ≤ δ*mass s := small (hi₂.trans (by linarith)) hd hm hc
  have hu : ‖(mass s:ℂ)*u‖ ≤ 3 * (δ*mass s) := by
    have h₃ := norm_sub_norm_le ((mass s:ℂ)*u) v
    have h₄ := norm_sub_norm_le v w
    linarith
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm'] at hu
  change ε ≤ ‖u‖ at hi
  unfold δ at hu
  linarith only [hu,mul_le_mul_of_nonneg_left hi hm'.le,mul_pos he hm']

end Pythagorean.Cube.FH
