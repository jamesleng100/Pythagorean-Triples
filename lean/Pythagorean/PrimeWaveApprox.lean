import Pythagorean.PrimeWaveLift

/-!
# The cost of changing values on multiples of a prime
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Gaussian Pythagorean.Cube Residues Sieve Concentration Finset
open scoped Classical

variable {M p H : ℕ} [NeZero M] {L : Eight → Lattice}

theorem change_mean {w v : ZMod M → ℂ} (hp : 0 < p) (hd : p ∣ M)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (he : ∀ x, ¬p ∣ x.val → w x = v x) :
    avg (fun x => ‖w x - v x‖) ≤ 2/(p:ℝ) := by
  have hh (x : ZMod M) : ‖w x - v x‖ ≤ 2 * flag (p ∣ x.val) := by
    by_cases hx : p ∣ x.val
    · rw [flag,if_pos hx,mul_one]
      exact (norm_sub_le _ _).trans (by linarith [hw x,hv x])
    simp [flag,hx,he x hx]
  refine (avg_mono hh).trans ?_
  rw [avg_mul]
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (rare_multiples hp hd) (by norm_num : (0:ℝ) ≤ 2)

theorem change_joint [NeZero (p^H)] (hL : Separate L) (hp : p.Prime)
    (hl : cap L < p) (hh : 0 < H) {w v : Eight → ZMod (p^H) → ℂ}
    (hw : ∀ i x, ‖w i x‖ ≤ 1) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (he : ∀ i x, ¬p ∣ x.val → w i x = v i x) :
    ‖cmean (weightAt L w) - cmean (weightAt L v)‖ ≤ Fintype.card Eight * (2/(p:ℝ)) := by
  let d := fun i (x : Plane (p^H)) =>
    ‖w i (project (p^H) (L i) x) - v i (project (p^H) (L i) x)‖
  have hd (i : Eight) : avg (d i) ≤ 2/(p:ℝ) :=
    (line_real hL hp hl i (fun y => ‖w i y-v i y‖)).trans_le
      (change_mean hp.pos (dvd_pow_self _ hh.ne') (hw i) (hv i) (he i))
  have hc (x) : ‖weightAt L w x - weightAt L v x‖ ≤ ∑ i, d i x :=
    prod_delta univ (fun i => hw i _) (fun i => hv i _)
  rw [← mean_sub]
  refine (norm_mean _).trans ((avg_mono hc).trans ?_)
  rw [avg_sum]
  refine (sum_le_sum (s := univ) (fun i _ => hd i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

variable [Fact p.Prime] {w : ZMod M → ℂ} {χ : (ZMod p)ˣ →* Circle}

def AgreesOnUnits (w : ZMod M → ℂ) (χ : (ZMod p)ˣ →* Circle) :=
  ∀ x : ZMod M, ¬p ∣ x.val → w x = lift χ x.val

theorem difference (hd : p ∣ M) (h : AgreesOnUnits w χ) (x : ZMod M) (hx : ¬p ∣ x.val) :
    w x = lift χ (ZMod.castHom hd (ZMod p) x) := by
  rw [h x hx]
  exact congrArg (lift χ) (by
    simpa only [map_natCast] using
      congrArg (ZMod.castHom hd (ZMod p)) (ZMod.natCast_zmod_val x))

theorem mean_difference (hd : p ∣ M) (hw : ∀ x, ‖w x‖ ≤ 1)
    (h : AgreesOnUnits w χ) (hχ : χ ≠ 1) : ‖cmean w‖ ≤ 2/(p:ℝ) := by
  have hc := change_mean (Fact.out : p.Prime).pos hd hw
    (fun x => lift_bound χ (ZMod.castHom hd (ZMod p) x)) (difference hd h)
  have hu := (norm_mean _).trans hc
  have hm : cmean (lift χ : ZMod p → ℂ) = 0 := by
    rw [cmean,MulChar.sum_eq_zero_of_ne_one (lift_ne hχ),zero_div]
  rwa [mean_sub,cast_mean hd (lift χ : ZMod p → ℂ),hm,sub_zero] at hu

theorem joint_difference [NeZero (p^H)] (hL : Separate L)
    (hl : cap L < p) (hh : 0 < H) {v : Eight → ZMod (p^H) → ℂ}
    (hv : ∀ i x, ‖v i x‖ ≤ 1) (ξ : Eight → (ZMod p)ˣ →* Circle)
    (he : ∀ i, AgreesOnUnits (v i) (ξ i)) :
    ‖cmean (weightAt L v) - cmean (weightAt L (fun i => (lift (ξ i) : ZMod p → ℂ)))‖ ≤
      Fintype.card Eight * (2/(p:ℝ)) := by
  let hd := dvd_pow_self p hh.ne'
  rw [← cast_joint hd L (fun i => (lift (ξ i) : ZMod p → ℂ))]
  exact change_joint hL Fact.out hl hh hv (fun i x => lift_bound (ξ i) _)
    (fun i => difference hd (he i))

end Pythagorean.PrimeWave

