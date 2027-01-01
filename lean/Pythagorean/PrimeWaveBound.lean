import Pythagorean.PrimeWavePad
import Pythagorean.CubeCentered
import Pythagorean.CubePlane

/-!
# Uniform transverse cancellation in the complete prime field
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Pythagorean.Cube Filter Finset Sieve Concentration
open scoped Classical

variable {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [Fintype Y]
    {L : X →+ Y} {w : Y →+ X} {g : X → ℂ} {ε : ℝ}

theorem pull_real (hw : ∀ t, L (w t) = t) (f : Y → ℝ) :
    avg (fun x => f (L x)) = avg f := by
  have he := congrArg Complex.re (mean_pull hw (fun y => (f y:ℂ)))
  simpa only [re_mean,Complex.ofReal_re] using he

theorem test_energy (hw : ∀ t, L (w t) = t) (hg : ∀ x, ‖g x‖ ≤ 1) (f : Y → ℂ) :
    ‖test L g f‖^2 ≤ avg (fun y => ‖f y‖^2) := by
  rw [test,← pull_real hw]
  refine (norm_mean_sq _).trans (avg_mono fun x => ?_)
  rw [norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) (hg x)) 2

theorem prime_bound (hs : Structure) {d : ℕ} (hd : 0 < d) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ p > Y, ∀ [Fact p.Prime] (ξ : (ZMod p)ˣ →* Circle), ξ ≠ 1 →
      ∀ (L : Plane p →+ ZMod p) (v : ZMod p →+ Plane p), (∀ t, L (v t) = t) →
      ∀ g, Factors L d g → ‖test L g (lift ξ)‖ ≤ ε := by
  obtain ⟨Q,R,_,hr,h⟩ := hs 2 d hd (ε/2) (half_pos he)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  obtain ⟨A,hA⟩ := exists_nat_gt (R^2 / (ε/2)^2)
  refine ⟨max Y A,?_⟩
  intro p hp inst ξ hξ L v hv g hg
  have hp' : p.Prime := Fact.out
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  have h₃ := hp'.two_le
  obtain ⟨K,hK,hres⟩ := hY (p-1) (by omega) p (by omega) (by omega)
  obtain ⟨j,hj⟩ := Signal.exists_unit_lift p
  have hu := transverse_error hv hg (half_pos he) (hres (ξ.comp j))
  rw [padded hj] at hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hu ?_).trans_eq (add_halves ε))
  have ht := test_energy hv hg.bounded (smooth (p-1) K (phaseAt (ξ.comp j)))
  simp_rw [smoothed hj] at ht
  have hb := ht.trans (energy_bound (lift_ne hξ) hK.bounded)
  have ha : R^2 / (p:ℝ) ≤ (ε/2)^2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp'.pos),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp
      (hA.le.trans (Nat.cast_le.mpr h₂.le))
  exact le_of_sq_le_sq (hb.trans ha) (half_pos he).le

end Pythagorean.PrimeWave

