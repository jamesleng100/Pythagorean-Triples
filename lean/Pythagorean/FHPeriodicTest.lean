import Pythagorean.FHProgressions
import Pythagorean.FHTwist
import Pythagorean.FHNull

/-!
# Uniformity of order two controls all tests of a bounded period
-/

noncomputable section

namespace Pythagorean.Cube.FH

open Filter Finset Sieve Concentration
open scoped Topology ComplexConjugate

open Sampling

namespace Fixed

variable {M q : ℕ} [NeZero M] [NeZero q]

theorem expand_weight (w : ZMod q → ℂ) (x : ZMod q) :
    w x = ∑ a, Fejer.fourier w a * Fejer.wave a (-x) := by
  have he (a : ZMod q) :
      Fejer.fourier (fun y => w (y+x)) a = Fejer.fourier w a * Fejer.wave a (-x) := by
    rw [Fejer.fourier,Fejer.fourier,← Sieve.mean_mul_right]
    rw [← Sieve.translate (fun y => w y * Fejer.wave a y * Fejer.wave a (-x)) x]
    simp only [mul_assoc,← Fejer.wave_add,add_neg_cancel_right]
  simpa only [he,zero_add] using (Fejer.fourier_sum (fun y => w (y+x))).symm

theorem roll_periodic {X : ℕ} (u : ZMod M → ℂ) (w : ZMod q → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1)
    {δ : ℝ} (hδ : ∀ a : ZMod q, ‖roll X u a 0‖ ≤ δ) :
    ‖part M X (fun n => u n * w n)‖ ≤ q * δ := by
  have he : part M X (fun n => u n * w n) =
      ∑ a : ZMod q, Fejer.fourier w a * roll X u (-a) 0 := by
    simp only [roll,part,zero_add,← mul_div_assoc,← sum_div,mul_sum]
    rw [sum_comm (s := (univ : Finset (ZMod q)))]
    refine congrArg (· / (M:ℂ)) (sum_congr rfl fun n _ => ?_)
    rw [expand_weight w (n : ZMod q),mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fejer.wave,mul_neg,neg_mul]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have h (a : ZMod q) (_ : a ∈ univ) : ‖Fejer.fourier w a * roll X u (-a) 0‖ ≤ δ := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hδ _)
    refine Sieve.mean_bound fun x => ?_
    rw [norm_mul,Fejer.wave_norm,mul_one]
    exact hw x
  exact (sum_le_sum h).trans_eq (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul])

/-- The modulus need not be prime. The estimate is uniform in the length of
the prefix and in every periodic weight of magnitude at most one. -/
theorem two_periodic (B : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ M : ℕ, ∀ [NeZero M], L ≤ M →
      ∀ q : ℕ, 0 < q → q ≤ B → ∀ v : ZMod M → ℂ, (∀ x, ‖v x‖ ≤ 2) →
        moment 1 v ≤ δ^4 → Cancels M q η (fun n => v n) := by
  let ε := min 1 (η/(2*((B:ℝ)+1)))
  have hp : 0 < ε := lt_min one_pos (by positivity)
  have hl : ε ≤ 1 := min_le_left _ _
  let c := (ε/8 * (ε/2)^2)^2
  have hc : 0 < c := by unfold c; positivity
  let δ := min 1 (c/2)
  have hd : 0 < δ := lt_min one_pos (half_pos hc)
  have hs : δ^4 < c := by
    have h : δ ≤ 1 := min_le_left _ _
    have ht : δ ≤ c/2 := min_le_right _ _
    rw [show δ^4 = δ^3 * δ by ring]
    exact (mul_le_of_le_one_left hd.le (pow_le_one₀ hd.le h)).trans_lt
      (ht.trans_lt (half_lt_self hc))
  obtain ⟨L,hL⟩ := exists_nat_gt (8/ε)
  refine ⟨δ,hd,L,?_⟩
  intro M hM hm q hq hB v hv h₂ X hx w hw
  have : NeZero q := ⟨hq.ne'⟩
  let u := fun x => (2:ℂ)⁻¹ * v x
  have hu (x) : ‖u x‖ ≤ 1 := by
    unfold u
    rw [norm_mul,norm_inv]
    norm_num <;> linarith [hv x]
  have h₁ : moment 1 u < c := by
    unfold u
    rw [moment_mul]
    refine (mul_le_of_le_one_left (Scale.moment_nn _ _) (pow_le_one₀ (norm_nonneg _) ?_)).trans_lt
      (h₂.trans_lt hs)
    norm_num
  have hg (a : ZMod q) : ‖roll X u a 0‖ ≤ ε :=
    le_of_not_gt fun ht => h₁.not_ge (roll_inverse hx hu a hp hl
      (hL.le.trans (Nat.cast_le.mpr hm)) ht.le)
  have ha := roll_periodic u w hw hg
  have hb : 2*((q:ℝ)*ε) ≤ η := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2*((B:ℝ)+1))).mp
      (show ε ≤ η/(2*((B:ℝ)+1)) from min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB : (q:ℝ) ≤ B) hp.le]
  have hz : part M X (fun n => v n * w n) = 2 * part M X (fun n => u n * w n) := by
    rw [part_mul]
    simp only [u,← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_mul]
  have ht : ‖part M X (fun n => v n * w n)‖ ≤ η := by
    rw [hz,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left ha zero_le_two).trans hb
  rw [part,norm_div,Complex.norm_natCast,div_le_iff₀
    (Nat.cast_pos.mpr (NeZero.pos M) : (0:ℝ) < M)] at ht
  exact ht

end Fixed

end Pythagorean.Cube.FH
