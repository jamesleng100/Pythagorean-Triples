import Pythagorean.LocalKeep
import Pythagorean.PrincipalExperiment

/-!
# Converting the box-normalized law comparison to a conditional comparison
-/

noncomputable section

namespace Pythagorean.Residues

open Gaussian Principal Finset Concentration Pythagorean.Cube Sieve
open scoped Classical

variable {Q N : ℕ} {L : Eight → Lattice} {E : Finset ℕ} {ε ρ : ℝ}
    {G : Type} [CommGroup G] {r : Plane Q} {T : ℕ → G} {S : ZMod Q → G} {U : D →* G}

def phase (ψ : Eight → G →* Circle) (x : Eight → G) := ∏ i, (ψ i (x i):ℂ)

def evaluate (L : Eight → Lattice) (T : ℕ → G) (z : Lattice) (i : Eight) :=
  T (lineNat L z i)

def shifts (L : Eight → Lattice) (S : ZMod Q → G) (r : Plane Q) (i : Eight) :=
  S (project Q (L i) r)

theorem law_count (ψ : Eight → G →* Circle)
    (hc : ‖diffLaw L r N T ψ‖ ≤ ε + ρ/2 * mass L r N) :
    ‖(∑ z ∈ points L r N, phase ψ (evaluate L T z)) -
      (∏ i, intLaw N T (ψ i)) * (points L r N).card‖ ≤
        ε * scale N + ρ/2 * (points L r N).card := by
  rw [diffLaw,corrLaw,total_one,← mul_div_assoc,← sub_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (scale_pos N),div_le_iff₀ (scale_pos _)] at hc
  rw [mass,add_mul,mul_assoc (ρ/2),div_mul_cancel₀ _ (scale_pos N).ne'] at hc
  exact hc

theorem variation (he : ∀ n : ℕ, 0 < n → n ≤ 2*N → n ∉ E → U (posNat n) = S n * T n)
    (r : Plane Q) (ψ : Eight → G →* Circle) :
    ‖(∑ z ∈ points L r N, phase ψ (valuesAt L U z / shifts L S r)) -
      ∑ z ∈ points L r N, phase ψ (evaluate L T z)‖ ≤ 2 * charge L E r N := by
  rw [← sum_sub_distrib,charge,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  by_cases hb : bad L E z
  · rw [flag,if_pos hb,mul_one]
    refine (norm_sub_le _ _).trans ?_
    simp [phase,norm_prod,Circle.norm_coe]
    <;> norm_num
  obtain ⟨hs,hr⟩ := mem_filter.mp hz
  have hm : valuesAt L U z / shifts L S r = evaluate L T z := by
    funext i
    obtain ⟨hn,hx,_⟩ := line_nat hs i
    change U (posNat (lineNat L z i)) / S (project Q (L i) r) = T (lineNat L z i)
    rw [he _ hn hx (fun h => hb ⟨i,h⟩),line_cast Q hs,hr,mul_div_cancel_left]
  rw [hm,sub_self,norm_zero,flag,if_neg hb,mul_zero]

theorem close_of_count {A : Finset Lattice} (ha : A.Nonempty)
    (F : Lattice → Eight → G) (T : ℕ → G) (N : ℕ)
    (hc : ∀ ψ : Eight → G →* Circle,
      ‖(∑ z ∈ A, phase ψ (F z)) - (∏ i, intLaw N T (ψ i)) * A.card‖ ≤ ρ * A.card) :
    ScalarNear (fun z : A => F z.val) (fun n : Interval N => T n.val) ρ := by
  intro ψ
  change ‖cmean (fun z : A => phase ψ (F z.val)) - ∏ i, intLaw N T (ψ i)‖ ≤ ρ
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ha
  have hC : (A.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ha).ne'
  have he (a b : ℂ) : a / A.card - b = (a - b*A.card) / A.card := by
    rw [sub_div,mul_div_cancel_right₀ _ hC]
  rw [cmean,Finset.sum_coe_sort _ (fun z => phase ψ (F z)),Fintype.card_coe,
    he,norm_div,Complex.norm_natCast,div_le_iff₀ hA]
  exact hc ψ

end Pythagorean.Residues

