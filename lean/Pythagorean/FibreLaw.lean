import Pythagorean.FibreCondition

/-!
# Conditional preservation on almost every fibre
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory MeasurableSpace Filter Relative

variable {X Y : Type} {U W : MeasurableSpace X} {V Z : MeasurableSpace Y}
  [m : MeasurableSpace X] [n : MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y]
  {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {π : X → Y}

theorem fibre_law (hu : U ≤ m) (hv : V ≤ n) (hw : W ≤ m) (hz : Z ≤ n)
    [@CountablyGenerated X W] [@CountablyGenerated Y Z]
    (hp : MeasurePreserving π μ ν) (hm : Measurable[U,V] π) (hd : Measurable[W,Z] π)
    (he : PreservesLaw μ ν π U V) (hl : PreservesLaw μ ν π (U ⊔ W) (V ⊔ Z)) :
    ∀ᵐ x ∂μ, PreservesLaw (conditional μ hu x) (conditional ν hv (π x)) π W Z := by
  have hs : Measurable[U ⊔ W,V ⊔ Z] π := by
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_sup]
    exact sup_le_sup hm.comap_le hd.comap_le
  have h₁ := project_kernel hu hv hp hm he
  have h₂ := project_kernel (sup_le hu hw) (sup_le hv hz) hp hs hl
  filter_upwards [h₁,passes hu h₂,two_steps μ hu hw,
    hp.quasiMeasurePreserving.ae (two_steps ν hv hz)] with x hx hh hX hY
  refine PreservesLaw.restrict_base (preserves_fixed hz (stationary hw) hx ?_)
    (le_fixed _ hw)
  filter_upwards [hh,hX,hx.quasiMeasurePreserving.ae hY] with y hy hy₁ hy₂
  rw [hy₁,hy₂]
  exact hy

end Pythagorean.Components

