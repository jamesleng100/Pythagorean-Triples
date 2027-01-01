import Pythagorean.PrimeWaveEnergy
import Pythagorean.SignalUnits

/-!
# The complete character is the padded multiplicative phase for N = p - 1
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Pythagorean.Cube Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

def circleUnit : Circle →* ℂˣ where
  toFun z := Units.mk0 (z:ℂ) (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero))
  map_one' := Units.ext Circle.coe_one
  map_mul' x y := Units.ext (Circle.coe_mul x y)

def lift (ξ : (ZMod p)ˣ →* Circle) := MulChar.ofUnitHom (circleUnit.comp ξ)

theorem lift_apply (ξ : (ZMod p)ˣ →* Circle) (x : (ZMod p)ˣ) :
    lift ξ x = (ξ x:ℂ) := by
  rw [lift,MulChar.ofUnitHom_coe]
  rfl

theorem lift_ne {ξ : (ZMod p)ˣ →* Circle} (h : ξ ≠ 1) : lift ξ ≠ 1 := by
  intro he
  refine h (MonoidHom.ext fun x => Subtype.ext ?_)
  rw [← lift_apply,he,MulChar.one_apply_coe,MonoidHom.one_apply,Circle.coe_one]

variable {ξ : (ZMod p)ˣ →* Circle} {j : D →* (ZMod p)ˣ}

theorem residue_phase (hj : Signal.UnitLift j) (ξ : (ZMod p)ˣ →* Circle)
    {n : ℕ} (hn : n ∈ Icc 1 (p-1)) : phaseAt (ξ.comp j) n = lift ξ n := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hp : p.Prime := Fact.out
  have hc : n.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h₁ (by omega))).symm
  rw [← hj n h₁ hc,lift_apply]
  rfl

theorem padded (hj : Signal.UnitLift j) (ξ : (ZMod p)ˣ →* Circle) :
    pad (p-1) p (ξ.comp j) = (lift ξ : ZMod p → ℂ) := by
  funext x
  rw [pad]
  by_cases hx : x = 0
  · simp [hx,MulChar.map_zero]
  have hn : x.val ∈ Icc 1 (p-1) := by
    have ha : x.val ≠ 0 := by
      intro he
      exact hx ((ZMod.natCast_zmod_val x).symm.trans (by rw [he,Nat.cast_zero]))
    rw [mem_Icc]
    have := x.val_lt
    omega
  rw [if_pos hn,residue_phase hj ξ hn,ZMod.natCast_zmod_val]

theorem smoothed (hj : Signal.UnitLift j) (ξ : (ZMod p)ˣ →* Circle)
    (K : ZMod p → ℂ) (x : ZMod p) :
    smooth (p-1) K (phaseAt (ξ.comp j)) x = raw (lift ξ) K x / (p:ℂ) := by
  rw [smooth,raw]
  refine congrArg (· / (p:ℂ)) ?_
  let f := fun t : ZMod p => lift ξ t * K (x-t)
  have he : (∑ a, lift ξ (x-a) * K a) = ∑ t, f t := by
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.subLeft x) f)
    refine sum_congr rfl fun a _ => ?_
    change _ = lift ξ (x-a) * K (x-(x-a))
    rw [sub_sub_cancel]
  rw [he,← sum_erase_add _ _ (mem_univ (0:ZMod p)),
    show f 0 = 0 by simp [f,MulChar.map_zero],add_zero]
  refine sum_bij' (fun n _ => (n:ZMod p)) (fun a _ => a.val) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact mem_erase.mpr ⟨fun h => Nat.not_dvd_of_pos_of_lt h₁ (by omega : n < p)
      ((ZMod.natCast_eq_zero_iff _ _).mp h),mem_univ _⟩
  · intro a ha
    have h₁ := (mem_erase.mp ha).1
    have h₂ : a.val ≠ 0 := fun h => h₁
      ((ZMod.natCast_zmod_val a).symm.trans (by rw [h,Nat.cast_zero]))
    have := a.val_lt
    rw [mem_Icc]
    omega
  · intro n hn
    have := mem_Icc.mp hn
    exact ZMod.val_natCast_of_lt (by omega)
  · exact fun a _ => ZMod.natCast_zmod_val _
  intro n hn
  rw [residue_phase hj ξ hn]
  rfl

end Pythagorean.PrimeWave

