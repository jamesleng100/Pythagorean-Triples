import Pythagorean.SignalCharacter

/-!
# Local continuity for the character reconstructed from limiting means
-/

noncomputable section

namespace Pythagorean.Signal

open Local Spectrum

theorem arch_upper {a b e : ℕ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e)
    (h : e*a ≤ (e+1)*b) : arch (posNat a/posNat b) ≤ 1/(e:ℝ) := by
  have h₁ : (e:ℝ)*a ≤ (e+1:ℝ)*b := by exact_mod_cast h
  rw [arch]
  change Real.log (((posNat a).val / (posNat b).val : ℚ):ℝ) ≤ _
  rw [posNat_val ha,posNat_val hb,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  refine (Real.log_le_sub_one_of_pos (by positivity : 0 < (a:ℝ) / b)).trans ?_
  field_simp
  linarith

theorem arch_bound {a b d e : ℕ} (he : 0 < e) (h : Window d e a b) :
    |arch (posNat a/posNat b)| ≤ 1/(e:ℝ) := by
  obtain ⟨ha,hb,_,_,h₁,h₂⟩ := h
  rw [abs_le]
  refine ⟨?_,arch_upper ha hb he h₁⟩
  have hh := arch_upper hb ha he h₂
  rw [arch_div] at hh ⊢
  linarith

namespace Data

variable {ι : Type} (d : Signal.Data ι) (h : d.value 0 ≠ 0)

theorem local_phase : LocalCharacter (d.archPhase h) := by
  intro ε he
  have hp : 0 < ‖d.value 0‖ := norm_pos_iff.mpr h
  obtain ⟨e,he'⟩ := exists_nat_gt (4/(ε*‖d.value 0‖))
  have he₀ : (0:ℝ) < e := lt_trans (by positivity) he'
  refine ⟨1,e,by decide,?_⟩
  intro a b hw
  rw [archPhase_apply,div_sub_one h,norm_div,div_lt_iff₀ hp]
  refine (d.distance _ _).trans_lt ?_
  rw [sub_zero]
  have hb := arch_bound (by exact_mod_cast he₀ : 0 < e) hw
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans_lt ?_
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ he₀,mul_comm]
  exact (div_lt_iff₀ (by positivity)).mp he'

end Data

end Pythagorean.Signal

