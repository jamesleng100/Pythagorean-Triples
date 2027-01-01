import Pythagorean.JointNear

/-!
# Uniform local continuity after resampling
-/

noncomputable section

namespace Pythagorean.Joint

open Sieve Local Successive Filter Spectrum

theorem chord_div (a b : Circle) :
    ‖(a:ℂ) - b‖ = ‖((a/b:Circle):ℂ) - 1‖ := by
  have hb : (b:ℂ) ≠ 0 := by simp
  rw [Circle.coe_div,div_sub_one hb,norm_div,Circle.norm_coe,div_one]

variable {χ : D →* Circle} {ε : ℝ}

theorem first_local_shift (hc : LocalCharacter χ) (he : 0 < ε) :
    ∀ᶠ i in five, ∀ p : ℕ, 0 < p → ∀ x y : Sample i,
      p * offset i.1 y.1.1 = offset i.1 x.1.1 →
      (∀ q : AtPrime (pool i).Y, q.val ≤ (pool i).R →
        p * (pool i).residue x.1.2 q ≡ (pool i).residue y.1.2 q [MOD power q]) →
      ‖(χ (posNat p):ℂ) * (χ (legOne (shape i x)):ℂ) - χ (legOne (shape i y))‖ < ε := by
  have ht := Metric.tendsto_nhds.mp (continuous_character hc) ε he
  obtain ⟨d,hd,δ,hδ,h⟩ := ht
  obtain ⟨e,he'⟩ := exists_nat_gt (6/δ)
  have he₀ : 0 < (e:ℝ) := lt_trans (by positivity) he'
  have hh : 6 * (1/(e:ℝ)) < δ := by
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ he₀]
    rw [mul_comm δ]
    exact (div_lt_iff₀ hδ).mp he'
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop (3*e)] with l hl
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop d] with r hr
  apply eventually_curry_iff.mpr
  filter_upwards with k
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop (d^(2*(r+7)+1))] with y hy
  filter_upwards with N p hp x b hA hn
  let i : Five := (l,r,k,y,N)
  have hs := first_shift i hd (hr.trans (Nat.le_add_right _ _)) (hy.trans
    (Nat.le_add_left _ _)) (show 0 < e by exact_mod_cast he₀) hl hp x b hA hn
  have hc' : posNat p * legOne (shape i x) / legOne (shape i b) ∈ cell d δ :=
    ⟨hs.1,hs.2.trans_lt hh⟩
  have hu : dist (χ (posNat p * legOne (shape i x) / legOne (shape i b)):ℂ) 1 < ε := h hc'
  rw [dist_eq_norm,map_div,map_mul,← chord_div,Circle.coe_mul] at hu
  exact hu

theorem local_refresh (hc : LocalCharacter χ) (he : 0 < ε) :
    ∀ᶠ i in five, ∀ x y : Sample i,
      ‖(χ (legOne (shape i x)):ℂ) - χ (legOne (shape i (refresh i x y)))‖ < ε := by
  filter_upwards [first_local_shift hc he] with i hi x y
  have hn (q : AtPrime (pool i).Y) (hq : q.val ≤ (pool i).R) :
      1 * (pool i).residue x.1.2 q ≡ (pool i).residue (refresh i x y).1.2 q [MOD power q] := by
    simp only [Scales.residue,Scales.exponent,Scales.unit,refresh,Scales.swapHigh,
      if_pos hq,one_mul]
    exact Nat.ModEq.refl _
  simpa only [pos_one,map_one,Circle.coe_one,one_mul] using
    hi 1 Nat.zero_lt_one x (refresh i x y) (one_mul _) hn

end Pythagorean.Joint

