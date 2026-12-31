import Pythagorean.IndependentSamples
import Pythagorean.FinitePrimeValues

/-!
# Interchanging the inputs above the lower cutoff
-/

noncomputable section

namespace Pythagorean.Sieve.Scales

open Concentration Bohr Set

variable (s : Scales) {J : Type} {N : ℕ}

abbrev Sample (J : Type) (N : ℕ) := (J × s.Draw) × Grid.Square N

def swapHigh (x y : s.Sample J N) : s.Sample J N :=
  ((x.1.1,fun p => if p.val ≤ s.R then x.1.2 p else y.1.2 p),x.2)

theorem restore (x y : s.Sample J N) :
    s.swapHigh (s.swapHigh x y) (s.swapHigh y x) = x := by
  suffices (fun p : AtPrime s.Y => if p.val ≤ s.R then (s.swapHigh x y).1.2 p
      else (s.swapHigh y x).1.2 p) = x.1.2 by
    exact Prod.ext (Prod.ext rfl this) rfl
  funext p
  simp only [swapHigh]
  split <;> rfl

def exchange : s.Sample J N × s.Sample J N ≃ s.Sample J N × s.Sample J N :=
  ⟨fun z => (s.swapHigh z.1 z.2,s.swapHigh z.2 z.1),
   fun z => (s.swapHigh z.1 z.2,s.swapHigh z.2 z.1),
   fun z => Prod.ext (s.restore z.1 z.2) (s.restore z.2 z.1),
   fun z => Prod.ext (s.restore z.1 z.2) (s.restore z.2 z.1)⟩

variable (A : J → ℕ) (B : ℕ) (ho : ∀ j, B ≤ A j)

def point (x : s.Sample J N) :=
  (s.grid x.1.2 (A x.1.1) B (ho x.1.1)).shape x.2

variable {G : Type} [CommGroup G] (η : D →* G) (H : Subgroup G)

theorem low_swap (x y : s.Sample J N) :
    s.lowProduct (s.swapHigh x y).1.2 η = s.lowProduct x.1.2 η :=
  s.low_equal _ η _ (fun p hp => by simp [swapHigh,hp])

theorem high_swap (x y : s.Sample J N) :
    s.highProduct (s.swapHigh x y).1.2 η = s.highProduct y.1.2 η :=
  s.high_equal _ η _ (fun p hp => by simp [swapHigh,hp.not_ge])

theorem exchange_list {E : Set Param} (f : G → G)
    (hf : ∀ p ∈ E, η (legOne p) = f (η (legTwo p))) (x y : s.Sample J N)
    (he : s.point A B ho (s.swapHigh x y) ∈ E)
    (ha : ¬ exceptional (outside η H) s.Y (s.point A B ho (s.swapHigh x y)))
    (hb : ¬ exceptional (outside η H) s.Y (s.point A B ho x)) :
    ∃ j : H × H, η (legOne (s.point A B ho x)) = f (j.1.val * s.highProduct y.1.2 η) * j.2.val := by
  have aux (w : s.Sample J N) (hw : ¬ exceptional (outside η H) s.Y (s.point A B ho w)) :
      η (legOne (s.point A B ho w)) / s.lowProduct w.1.2 η ∈ H ∧
      η (legTwo (s.point A B ho w)) / s.highProduct w.1.2 η ∈ H :=
    block_remainders η H s w.1.2 (ho w.1.1) w.2 hw
  obtain ⟨h₁,h₂⟩ := aux _ ha
  rw [low_swap] at h₁
  rw [high_swap] at h₂
  have ht := H.div_mem (aux x hb).1 h₁
  rw [div_div_div_cancel_right] at ht
  refine ⟨(⟨_,h₂⟩,⟨_,ht⟩),?_⟩
  dsimp only
  rw [div_mul_cancel,← hf _ he,mul_comm,div_mul_cancel]

variable [Fintype J] [Nonempty J] [Fintype H]

theorem exchange_bound {E : Set Param} (hd : Determines η E) (N : ℕ)
    {ε : ℝ} (ha : ∀ b, (s.law A B ho N).mean (fun p => flag (η (legOne p) = b)) ≤ ε) :
    (s.law A B ho N).mean (E.indicator fun _ => (1:ℝ)) ≤
      2 * (s.law A B ho N).mean (fun p => flag (exceptional (outside η H) s.Y p)) +
        Fintype.card (H × H) * ε := by
  classical
  obtain ⟨f,hf⟩ := rule_of_determines hd
  let shape := @point s J N A B ho
  have hm (u : Param → ℝ) : (s.law A B ho N).mean u = avg (fun x => u (shape x)) :=
    Weights.sample_mean _ _
  simp only [hm] at ha ⊢
  have he (p : Param) : E.indicator (fun _ => (1:ℝ)) p = flag (p ∈ E) := by
    by_cases hp : p ∈ E <;> simp [flag,hp]
  simp only [he]
  exact sample_bound s.exchange (fun x => shape x ∈ E)
    (fun x => exceptional (outside η H) s.Y (shape x)) (fun x => η (legOne (shape x)))
    (fun y (j : H × H) => f (j.1.val * s.highProduct y.1.2 η) * j.2.val)
    (exchange_list (N := N) s A B ho η H f hf) ha

end Pythagorean.Sieve.Scales

