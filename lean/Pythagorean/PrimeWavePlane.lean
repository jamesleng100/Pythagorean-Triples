import Pythagorean.PrimeWaveBound
import Pythagorean.LocalPrime

/-!
# A nonprincipal unit character on one of the eight forms at a large prime
-/

noncomputable section

namespace Pythagorean.PrimeWave

open Gaussian Pythagorean.Cube Residues Finset Sieve
open scoped Classical

variable {L : Eight → Lattice} {ε : ℝ} {p : ℕ}

theorem lift_bound [Fact p.Prime] (ξ : (ZMod p)ˣ →* Circle) (x : ZMod p) :
    ‖lift ξ x‖ ≤ 1 := by
  by_cases h : x = 0
  · simp [h,MulChar.map_zero]
  change ‖lift ξ (Units.mk0 x h : (ZMod p)ˣ)‖ ≤ 1
  rw [lift_apply,Circle.norm_coe]

theorem plane_bound (hs : Structure) (hL : Separate L) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ p > Y, ∀ [Fact p.Prime] (w : Eight → ZMod p → ℂ),
      (∀ j x, ‖w j x‖ ≤ 1) → ∀ i : Eight, ∀ ξ : (ZMod p)ˣ →* Circle, ξ ≠ 1 →
        w i = (lift ξ : ZMod p → ℂ) → ‖cmean (weightAt L w)‖ ≤ ε := by
  obtain ⟨Y,hY⟩ := prime_bound hs (by decide : 0 < 7) he
  refine ⟨max Y (cap L),?_⟩
  intro p hp inst w hw i ξ hξ hi
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  let s := univ.erase i
  let g := ∏ j ∈ s, fun x => w j (project p (L j) x)
  have hg : Factors (project p (L i)) 7 g := by
    have hc : s.card = 7 := by
      rw [show s = univ.erase i from rfl,card_erase_of_mem (mem_univ i),card_univ]
      simp [Eight,Four]
    rw [← hc]
    apply Factors.prod
    intro j hj
    exact transverse_form (hL _ _ (mem_erase.mp hj).1.symm)
      ((det_cap L i j).trans_lt h₂) _ (hw j)
  let j : Eight := (i.1,!i.2)
  have hij : i ≠ j := by
    intro hh
    have ha := congrArg Prod.snd hh
    cases hi : i.2 <;> simp [j,hi] at ha
  have ht := hY p h₁ ξ hξ _ (direction p (L i) (L j))
    (direction_fst (hL _ _ hij) ((det_cap L i j).trans_lt h₂)) g hg
  have hx : weightAt L w = fun x => lift ξ (project p (L i) x) * g x := by
    funext x
    rw [weightAt,← mul_prod_erase _ _ (mem_univ i),hi]
    simp only [g,s,prod_apply]
  rw [hx]
  exact ht

theorem residue_defect (hs : Structure) (hL : Separate L) (he : 0 < ε) :
    ∃ Y : ℕ, ∀ p > Y, ∀ [Fact p.Prime] (ξ : Eight → (ZMod p)ˣ →* Circle),
      (∃ i, ξ i ≠ 1) → ‖defect L (fun i => (lift (ξ i) : ZMod p → ℂ))‖ ≤ ε := by
  obtain ⟨Y,hY⟩ := plane_bound hs hL he
  refine ⟨Y,?_⟩
  intro p hp inst ξ hξ
  obtain ⟨i,hi⟩ := hξ
  have hm : cmean (lift (ξ i) : ZMod p → ℂ) = 0 := by
    rw [cmean,MulChar.sum_eq_zero_of_ne_one (lift_ne hi),zero_div]
  rw [defect,prod_eq_zero (mem_univ i) hm,sub_zero]
  exact hY p hp _ (fun j => lift_bound (ξ j)) i _ hi rfl

end Pythagorean.PrimeWave

