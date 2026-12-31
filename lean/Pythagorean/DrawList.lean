import Pythagorean.LocalSamples
import Pythagorean.DrawDistance

/-!
# The local correction changes by a fixed finite list under high-input exchange
-/

noncomputable section

namespace Pythagorean.Local

open Set Sieve Labels

variable {s : Scales} {d : ℕ} {G : Type} [CommGroup G] {g : D → G}

theorem exchange_slice (hd : 0 < d) (hy : d ≤ s.Y)
    {J : Type} (A : J → ℕ) (B : ℕ) (ho : ∀ j, B ≤ A j) {N : ℕ} (x y : s.Sample J N) :
    legOne (s.point A B ho (s.swapHigh x y)) / legOne (s.point A B ho x) ∈
      slice d (unitClasses d) (Real.log 4) := by
  have hh (w : s.Sample J N) :
      coset d (legOne (s.point A B ho w)) / s.lowProduct w.1.2 (coset d) ∈ unitClasses d := by
    refine (s.block_remainders (coset d) (unitClasses d) w.1.2 (ho w.1.1) w.2 ?_).1
    rintro ⟨p,hp,hb,hp',_⟩
    exact hb (prime_class hd hp (hy.trans_lt hp'))
  constructor
  · have h := hh (s.swapHigh x y)
    rw [s.low_swap] at h
    have ht := (unitClasses d).div_mem h (hh x)
    rw [div_div_div_cancel_right] at ht
    rw [map_div]
    exact ht
  exact nearby_draws (ho := ho x.1.1) x.2 (s.swapHigh x y).1.2 x.1.2

theorem FiniteNear.draw_list (hg : FiniteNear g) (hf : FiniteDefect g) :
    ∃ (d : ℕ) (C : Set G), C.Finite ∧ ∀ (s : Scales), d ≤ s.Y →
      ∀ {J : Type} (A : J → ℕ) (B : ℕ) (ho : ∀ j, B ≤ A j) {N : ℕ} (x y : s.Sample J N),
      g (legOne (s.point A B ho (s.swapHigh x y))) / g (legOne (s.point A B ho x)) ∈ C := by
  obtain ⟨d,hd,δ,hδ,hh⟩ := hg.cell_image
  have hc := finite_on_slice hf hh hδ (units_finite hd) (Real.log 4)
  obtain ⟨T,hT⟩ := hf
  refine ⟨d,_,hc.image2 (· * ·) T.finite_toSet,?_⟩
  intro s hy J A B ho N x y
  let a := legOne (s.point A B ho (s.swapHigh x y))
  let b := legOne (s.point A B ho x)
  obtain ⟨t,ht,he⟩ := hT (a/b) b
  rw [div_mul_cancel] at he
  refine ⟨_,⟨a/b,exchange_slice hd hy A B ho x y,rfl⟩,t,ht,?_⟩
  change g (a/b) * t = g a / g b
  rw [he,mul_right_comm (g (a/b)) (g b) t,mul_div_cancel_right]

end Pythagorean.Local

