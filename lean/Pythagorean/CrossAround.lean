import Mathlib

/-!
# The four surrounding parameters of an operator square

Any three have product law. The four specified orders suffice
for all permutations and all the pair marginals.
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {σ : Measure Ω} {μ ν κ ρ : Measure X}
  [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] {x y c d : Ω → X}

abbrev Triple (σ : Measure Ω) (μ ν κ : Measure X) (x y c : Ω → X) : Prop :=
  MeasurePreserving (fun w => (x w,y w,c w)) σ (μ.prod (ν.prod κ))

theorem Triple.rot (h : Triple σ μ ν κ x y c) : Triple σ ν κ μ y c x :=
  (measurePreserving_prodAssoc ν κ μ).comp (Measure.measurePreserving_swap.comp h)

theorem Triple.swap (h : Triple σ μ ν κ x y c) : Triple σ μ κ ν x c y :=
  ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp h

theorem Triple.front (h : Triple σ μ ν κ x y c) : Triple σ ν μ κ y x c :=
  h.rot.swap

theorem Triple.last (h : Triple σ μ ν κ x y c) :
    MeasurePreserving (fun t => (y t,c t)) σ (ν.prod κ) :=
  measurePreserving_snd.comp (show MeasurePreserving _ _ _ from h)

theorem Triple.first (h : Triple σ μ ν κ x y c) : MeasurePreserving x σ μ :=
  measurePreserving_fst.comp (show MeasurePreserving _ _ _ from h)

structure Around (σ : Measure Ω) (μ ν κ ρ : Measure X) (x y c d : Ω → X) : Prop where
  xcd : Triple σ μ κ ρ x c d
  ycd : Triple σ ν κ ρ y c d
  cxy : Triple σ κ μ ν c x y
  dxy : Triple σ ρ μ ν d x y

namespace Around

variable (p : Around σ μ ν κ ρ x y c d)
include p

theorem transpose : Around σ κ ρ μ ν c d x y := ⟨p.cxy,p.dxy,p.xcd,p.ycd⟩

theorem reverse : Around σ μ ν ρ κ x y d c := ⟨p.xcd.swap,p.ycd.swap,p.dxy,p.cxy⟩

theorem flip : Around σ ν μ κ ρ y x c d := p.transpose.reverse.transpose

theorem xc : MeasurePreserving (fun t => (x t,c t)) σ (μ.prod κ) := p.xcd.rot.rot.last
theorem xd : MeasurePreserving (fun t => (x t,d t)) σ (μ.prod ρ) := p.xcd.front.last
theorem yd : MeasurePreserving (fun t => (y t,d t)) σ (ν.prod ρ) := p.ycd.front.last

end Around
end Pythagorean.Cross

