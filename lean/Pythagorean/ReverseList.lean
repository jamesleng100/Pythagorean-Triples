import Pythagorean.DrawList

/-!
# Predicting the second value from an independent low input
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Concentration

variable {G : Type} [CommGroup G] {f : D → G} {J : Type} {N : ℕ} {B C : Set G}
  {s : Scales} {E : Set Param}

abbrev Choices (B C : Set G) (H : Subgroup G) := (C × H) × (B × B) × H

def prediction (F : G → G) {H : Subgroup G} (u v : G) (j : Choices B C H) : G :=
  F (j.1.1.val * u * (j.1.2.val * v)) * (j.2.1.1.val / j.2.1.2.val * j.2.2.val)

theorem reverse_list (η : D →* G) (H : Subgroup G) (F : G → G)
    (hf : ∀ p ∈ E, f (legTwo p) = F (f (legOne p)))
    (A : J → ℕ) (b : ℕ) (ho : ∀ j, b ≤ A j)
    (x y : s.Sample J N)
    (hb : ∀ z : s.Sample J N, f (legTwo (s.point A b ho z)) /
      η (legTwo (s.point A b ho z)) ∈ B)
    (hc : (f (legOne (s.point A b ho (s.swapHigh y x))) /
      η (legOne (s.point A b ho (s.swapHigh y x)))) /
      (f (legOne (s.point A b ho y)) / η (legOne (s.point A b ho y))) ∈ C)
    (he : s.point A b ho (s.swapHigh y x) ∈ E)
    (ha : ¬ exceptional (outside η H) s.Y (s.point A b ho (s.swapHigh y x)))
    (hx : ¬ exceptional (outside η H) s.Y (s.point A b ho x)) :
    ∃ j : Choices B C H, f (legTwo (s.point A b ho x)) =
      prediction F (f (legOne (s.point A b ho y)) / η (legOne (s.point A b ho y)))
        (s.lowProduct y.1.2 η) j := by
  let a := legOne (s.point A b ho (s.swapHigh y x))
  let c := legTwo (s.point A b ho (s.swapHigh y x))
  let d := legTwo (s.point A b ho x)
  have aux (w : s.Sample J N) (hw : ¬ exceptional (outside η H) s.Y (s.point A b ho w)) :
      η (legOne (s.point A b ho w)) / s.lowProduct w.1.2 η ∈ H ∧
      η (legTwo (s.point A b ho w)) / s.highProduct w.1.2 η ∈ H :=
    s.block_remainders η H w.1.2 (ho w.1.1) w.2 hw
  obtain ⟨h₁,h₂⟩ := aux _ ha
  rw [s.low_swap] at h₁
  rw [s.high_swap] at h₂
  have ht := H.div_mem (aux x hx).2 h₂
  rw [div_div_div_cancel_right] at ht
  refine ⟨((⟨_,hc⟩,⟨_,h₁⟩),(⟨_,hb x⟩,⟨_,hb (s.swapHigh y x)⟩),⟨_,ht⟩),?_⟩
  simp only [prediction,div_mul_cancel,← hf _ he]
  change f d = f c * (f d / η d / (f c / η c) * (η d / η c))
  rw [div_div_div_comm,div_mul_cancel,mul_comm,div_mul_cancel]

end Pythagorean.Local

