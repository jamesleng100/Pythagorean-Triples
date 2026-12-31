import Pythagorean.LocalCells
import Pythagorean.LocalLimit

/-!
# Small local shifts for the second-ratio character averages
-/

noncomputable section

namespace Pythagorean.Local

open Spectrum Spectrum.Polynomial Sieve Successive Filter
open scoped Topology

def rad (e : ℕ) := Real.log (((e:ℝ)+2)/(e+1))

theorem rad_pos (e : ℕ) : 0 < rad e :=
  Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))

theorem upper_of_log {a b e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : arch (posNat a / posNat b) < rad e) : e*a ≤ (e+1)*b := by
  have he := Real.exp_lt_exp.mpr h
  rw [arch,rad,Real.exp_log (real_pos _),Real.exp_log (by positivity)] at he
  change (( (posNat a).val / (posNat b).val : ℚ) : ℝ) < _ at he
  rw [posNat_val ha,posNat_val hb,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    div_lt_div_iff₀ (by positivity) (by positivity)] at he
  by_cases h₁ : a ≤ b
  · exact (Nat.mul_le_mul_left e h₁).trans (Nat.mul_le_mul_right _ (by omega))
  have h₁' : (b:ℝ) < a := by exact_mod_cast lt_of_not_ge h₁
  have hh : (e:ℝ)*a ≤ (e+1)*b := by nlinarith
  exact_mod_cast hh

theorem window_of_cell {d e : ℕ} {q : D} (h : q ∈ cell d (rad e)) :
    ∃ a b : ℕ, Window d e a b ∧ posNat a / posNat b = q := by
  obtain ⟨⟨a,b,ha,hb,hc,hm,rfl⟩,h⟩ := h
  have hi := abs_lt.mp h
  refine ⟨a,b,⟨ha,hb,hc,hm,upper_of_log ha hb hi.2,upper_of_log hb ha ?_⟩,rfl⟩
  rw [arch_div]
  rw [arch_div] at hi
  linarith

theorem continuous_character {χ : D →* Circle} (h : LocalCharacter χ) :
    Tendsto (fun q => (χ q:ℂ)) near (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨d,e,hd,he⟩ := h ε hε
  filter_upwards [cell_mem hd (rad_pos e)] with q hq
  obtain ⟨a,b,hw,rfl⟩ := window_of_cell hq
  rw [dist_eq_norm]
  exact he _ _ hw

theorem for_second {P : Ultrafilter Five} (hp : (P : Filter Five) ≤ five)
    (ha : Cancellation) (χ : D →* Circle) :
    Tendsto (fun j : D × Five => (1 - (χ j.1:ℂ)) *
      (average (weights j.2) legTwo).symbol (asFreq χ)) (near.curry (P : Filter Five)) (𝓝 0) := by
  have hχ : phase (asFreq χ) = χ := MonoidHom.ext fun _ => rfl
  by_cases he : LocalCharacter (phase (asFreq χ))
  · have ht : Tendsto (fun j : D × Five => (χ j.1:ℂ)) (near.curry (P : Filter Five)) (𝓝 1) := by
      rw [hχ] at he
      intro s hs
      change ∀ᶠ j in near.curry (P : Filter Five), (χ j.1:ℂ) ∈ s
      apply eventually_curry_iff.mpr
      exact ((continuous_character he).eventually hs).mono fun q hq =>
        Eventually.of_forall fun _ => hq
    have hs : Tendsto (fun j : D × Five => (average (weights j.2) legTwo).symbol (asFreq χ))
        (near.curry (P : Filter Five)) (𝓝 1) :=
      Tendsto.curry (f := fun (_ : D) i => (average (weights i) legTwo).symbol (asFreq χ))
        (Eventually.of_forall fun _ => (local_limit he).mono_left hp)
    simpa only [sub_self,zero_mul] using (ht.const_sub 1).mul hs
  apply Tendsto.curry (f := fun q i =>
    (1 - (χ q:ℂ)) * (average (weights i) legTwo).symbol (asFreq χ))
  exact Eventually.of_forall fun q => by
    simpa only [mul_zero] using ((ha _ he).mono_left hp).const_mul (1-(χ q:ℂ))

end Pythagorean.Local

