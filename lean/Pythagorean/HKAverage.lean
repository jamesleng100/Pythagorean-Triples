import Pythagorean.HKTable

/-!
# Averaging the cube recovers a relation in the group of symbols
-/

noncomputable section

namespace Pythagorean.Cube.Scale

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

variable {S : Scale}

variable {d : ℕ} {ha : Algebra S d} {F : S.Table} {P : ℕ → Symbol ha}

theorem Profile.average (hf : Profile ha F P) (n a : ℕ)
    {q : S.Ph} (hq : symbol ha q = Poly.diff n P a)
    {f : S.Arr} (hb : Disk f) (hz : Null d f) :
    Tendsto (fun i => cmean fun t =>
      (f * val (q⁻¹)) i t * cube n (row F i t)) S.U (𝓝 0) := by
  induction n generalizing F P with
  | zero =>
    let R (i : ℕ) (t x : S.G i) := row F i t (x+a*t)
    have he (i : ℕ) (t : S.G i) : cube 0 (row F i t) = cmean (R i t) :=
      (translate (row F i t) (a*t)).symm
    simp_rw [he]
    apply table_mean
    intro x
    let r : S.Ph := fun i t => F i t (a*t + x i)
    have hr : Lower d (r/q) := (symbol_eq ha _ _).mp ((hf a x).trans hq.symm)
    have h := hr f hb hz
    rw [div_eq_mul_inv,mul_comm r,val_mul,← mul_assoc] at h
    unfold Silent at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    apply congrArg cmean
    funext t
    simp only [Pi.mul_apply,R,row,r,val,add_comm (x i)]
  | succ n ih =>
    let R (i : ℕ) (t x : S.G i) := cube n (diff (x+t) (row F i t))
    have he (i : ℕ) (t : S.G i) : cube (n+1) (row F i t) = cmean (R i t) :=
      (translate (fun x => cube n (diff x (row F i t))) t).symm
    simp_rw [he]
    apply table_mean
    intro x
    rw [Poly.diff_right] at hq
    simpa only [table_diff,R] using ih (hf.delta x) hq

theorem Profile.trivial (hf : Profile ha F P) (n a : ℕ)
    (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i) (hn : ¬ Tendsto m S.U (𝓝 0))
    (he : ∀ i t, cube n (row F i t) = (m i:ℂ)) :
    Poly.diff n P a = 0 := by
  obtain ⟨q,hq⟩ := QuotientGroup.mk'_surjective (localGroup ha) (Poly.diff n P a).toMul
  have hq' : symbol ha q = Poly.diff n P a := congrArg Additive.ofMul hq
  rw [← hq',symbol_zero]
  suffices hl : Lower d (q⁻¹) by simpa using hl.inv
  intro f hb hz
  have h := hf.average n a hq' hb hz
  simp_rw [he,mean_mul_right] at h
  obtain ⟨ε,hε,hh⟩ := persistent hm hn
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mp h).div_const ε
  rw [zero_div] at ht
  rw [Silent,tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hh] with i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hm i),le_div_iff₀ hε]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)

end Pythagorean.Cube.Scale
