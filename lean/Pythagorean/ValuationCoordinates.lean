import Pythagorean.Coincidences
import Pythagorean.ScalarRow

/-!
# Every valuation of the coefficient field is locally finite on the scalar map
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter Successive Commuting Sieve Labels

variable {K : Type} [Field K] {a b c : K} {f : D → Kˣ} {P : Ultrafilter Five} {E : Set Param}

abbrev sizeMap (V : ValuationSubring K) : Kˣ →* V.ValueGroupˣ :=
  Units.map (V.valuation : K →* V.ValueGroup)

theorem value_collision (V : ValuationSubring K) (h : a+b+c = 0) :
    V.valuation a = V.valuation b ∨ V.valuation a = V.valuation c ∨ V.valuation b = V.valuation c := by
  by_cases he : V.valuation a = V.valuation b
  · exact Or.inl he
  have hh := V.valuation.map_add_of_distinct_val he
  rw [eq_neg_of_add_eq_zero_left h,V.valuation.map_neg] at hh
  rcases le_total (V.valuation a) (V.valuation b) with h|h
  · rw [max_eq_right h] at hh
    exact Or.inr (.inr hh.symm)
  rw [max_eq_left h] at hh
  exact Or.inr (.inl hh.symm)

def ValuationControl (f : D → Kˣ) : Prop :=
  ∀ V : ValuationSubring K, FiniteNear (sizeMap V ∘ f)

theorem local_valuations (ht : RotationTest weights P)
    (hp : (P : Filter Five) ≤ five) (ha : Cancellation)
    (hf : FiniteDefect f) (he : ¬ Rare weights P E)
    (ha' : a ≠ 0) (hb' : b ≠ 0) (hc' : c ≠ 0) (h : Row f E a b c) :
    ValuationControl f := by
  intro V
  let χ := sizeMap V
  refine three_collisions ht hp ha (hf.map χ) he (χ (Units.mk0 a ha'))
    (χ (Units.mk0 b hb')) (χ (Units.mk0 c hc')) ?_
  intro p hh
  have he' := value_collision V (h p hh)
  rw [map_mul,map_mul] at he'
  rcases he' with he'|he'|he'
  · exact Or.inl (Units.ext he')
  · exact Or.inr (.inl (Units.ext he'))
  · exact Or.inr (.inr (Units.ext he'))

end Pythagorean.Local

